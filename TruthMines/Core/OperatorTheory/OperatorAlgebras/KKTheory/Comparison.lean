module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory.KKGroup
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.IndexMap
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.ComplexK
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.Suspension

@[expose] public section

/-!
# The Classical Comparison Isomorphism `KK(ℂ, B) ≅ K₀(B)`

This file establishes the classical isomorphism `KK(ℂ, B) ≃+ K₀(B)` for every σ-unital
$C^*$-algebra $B$ (Kasparov 1980; Blackadar §17.5.5; Jensen–Thomsen Ch. 2), connecting directly
to `CStarKTheory.K0` and `CStarKTheory.K1.indexMap`:

- `CStarDouble` and `diffK0`: the difference-element class $[p, q]_0 \in K_0(I)$ for projections
  $p, q \in M_n(A)$ with $p - q \in M_n(I)$, constructed via `CStarKTheory.K0.splitExactEquiv`.
- `unitizationMatAction`: the unital $*$-representation $M_n(B^+) \to \mathcal{L}_B(B^n)$ mapping
  $M_n(B)$ into $\mathcal{K}_B(B^n)$.
- `fredholmIndex`: the $K_0(B)$-valued index of a Fredholm operator $S \in \mathcal{L}_B(E_0, E_1)$
  between countably generated Hilbert $B$-modules, defined via `kasparov_stabilization`,
  `CStarKTheory.K1.indexMap`, and `K0.compactEquiv`.
- `K0.toKK : K0 B →+ KK ℂ B` and `KK.toK0 : KK ℂ B →+ K0 B`.
- `KK.equivK0 : KK ℂ B ≃+ K0 B` (for all σ-unital $B$).
- `KK.equivK0Unital : KK ℂ B ≃+ K0Unital B` (for all unital $B$).
- `kkComplexEquiv : KK ℂ ℂ ≃+ ℤ` and `instNontrivialKKComplex : Nontrivial (KK ℂ ℂ)`.
-/

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory

open CStarKTheory
open scoped Matrix ComplexOrder

universe v

lemma adj_smul_comp {B E F G : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]
    (c : ℂ) (S : Adjointable B F G) (T : Adjointable B E F) :
    (c • S).comp T = c • (S.comp T) :=
  Adjointable.ext fun _ => rfl

lemma comp_compact_comp_r {B F G : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G] [CompleteSpace G]
    (S : Adjointable B F G) (T : Adjointable B G F) {K : Adjointable B F F}
    (hK : K ∈ compactClosedStarIdeal B F) :
    S.comp (K.comp T) ∈ compactClosedStarIdeal B G := by
  have heq : S.comp (K.comp T) = (S.comp K).comp T := Adjointable.ext fun _ => rfl
  rw [heq]; exact comp_compact_comp_mem S hK T

private lemma k0ClassOf_congr {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {n : ℕ} {p q : Mat n A} {hp : IsStarProjection p} {hq : IsStarProjection q} (h : p = q) :
    K0Unital.classOf p hp = K0Unital.classOf q hq :=
  congrArg K0Unital.of (Quotient.sound (projZeroEq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h)))))

lemma adj_comp_smul {B E F G : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]
    (S : Adjointable B F G) (c : ℂ) (T : Adjointable B E F) :
    S.comp (c • T) = c • (S.comp T) :=
  Adjointable.ext fun x => S.map_smul c (T x)

@[simp]
private lemma inlOp_fst {B E₁ E₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (x : E₁) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) (inlOp B E₁ E₂ x)).1 = x := by
  simp [inlOp]

@[simp]
private lemma inlOp_snd {B E₁ E₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (x : E₁) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) (inlOp B E₁ E₂ x)).2 = 0 := by
  simp [inlOp]

@[simp]
private lemma inrOp_fst {B E₁ E₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (y : E₂) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) (inrOp B E₁ E₂ y)).1 = 0 := by
  simp [inrOp]

@[simp]
private lemma inrOp_snd {B E₁ E₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (y : E₂) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) (inrOp B E₁ E₂ y)).2 = y := by
  simp [inrOp]

@[simp]
private lemma inlOp_adj_apply {B E₁ E₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (p : DirectSumMod B E₁ E₂) :
    (inlOp B E₁ E₂).adj p = (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).1 := rfl

@[simp]
private lemma inrOp_adj_apply {B E₁ E₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (p : DirectSumMod B E₁ E₂) :
    (inrOp B E₁ E₂).adj p = (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).2 := rfl

@[simp]
private lemma diagOp_fst_toFun {B E₁ F₁ E₂ F₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
    (S : Adjointable B E₁ F₁) (T : Adjointable B E₂ F₂) (p : DirectSumMod B E₁ E₂) :
    (WithCStarModule.equiv Bᵐᵒᵖ (F₁ × F₂) ((diagOp S T).toFun p)).1 =
      S (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).1 := by
  change S _ + 0 = S _; exact add_zero _

@[simp]
private lemma diagOp_snd_toFun {B E₁ F₁ E₂ F₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
    (S : Adjointable B E₁ F₁) (T : Adjointable B E₂ F₂) (p : DirectSumMod B E₁ E₂) :
    (WithCStarModule.equiv Bᵐᵒᵖ (F₁ × F₂) ((diagOp S T).toFun p)).2 =
      T (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).2 := by
  change 0 + T _ = T _; exact zero_add _

@[simp]
private lemma diagOp_fst_val {B E₁ F₁ E₂ F₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
    (S : Adjointable B E₁ F₁) (T : Adjointable B E₂ F₂) (p : DirectSumMod B E₁ E₂) :
    ((diagOp S T).toFun p).1 = S p.1 := by
  change S _ + 0 = S _; exact add_zero _

@[simp]
private lemma diagOp_snd_val {B E₁ F₁ E₂ F₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
    (S : Adjointable B E₁ F₁) (T : Adjointable B E₂ F₂) (p : DirectSumMod B E₁ E₂) :
    ((diagOp S T).toFun p).2 = T p.2 := by
  change 0 + T _ = T _; exact zero_add _

@[simp]
private lemma directSum_symm_fst {B E₁ E₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (a : E₁) (b : E₂) :
    ((WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).symm (a, b)).1 = a := rfl

@[simp]
private lemma directSum_symm_snd {B E₁ E₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (a : E₁) (b : E₂) :
    ((WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).symm (a, b)).2 = b := rfl

private lemma directSum_ext {B E₁ E₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    {p q : DirectSumMod B E₁ E₂} (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q :=
  (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).injective (Prod.ext h1 h2)

private lemma diagOp_comp_het {B E₁ E₂ F₁ F₂ G₁ G₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [SMul Bᵐᵒᵖ G₁] [CStarModule Bᵐᵒᵖ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [SMul Bᵐᵒᵖ G₂] [CStarModule Bᵐᵒᵖ G₂]
    (S₁ : Adjointable B F₁ G₁) (S₂ : Adjointable B F₂ G₂)
    (T₁ : Adjointable B E₁ F₁) (T₂ : Adjointable B E₂ F₂) :
    (diagOp S₁ S₂).comp (diagOp T₁ T₂) = diagOp (S₁.comp T₁) (S₂.comp T₂) :=
  Adjointable.ext fun p => directSum_ext
    (by simp [diagOp, blockOp])
    (by simp [diagOp, blockOp])

private lemma conj_diagOp_left_sub_id {B E₀ E₁ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [SMul Bᵐᵒᵖ E₀] [CStarModule Bᵐᵒᵖ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    (S : Adjointable B E₀ E₁)
    (U₀ : AdjointableEquiv B (DirectSumMod B E₀ (StdHilbert B)) (StdHilbert B))
    (U₁ : AdjointableEquiv B (DirectSumMod B E₁ (StdHilbert B)) (StdHilbert B)) :
    let S' := U₁.toAdjointable.comp ((diagOp S (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable)
    S'.adj.comp S' - Adjointable.id B (StdHilbert B) =
      U₀.toAdjointable.comp ((diagOp (S.adj.comp S - Adjointable.id B E₀) (0 : Adjointable B (StdHilbert B) (StdHilbert B))).comp U₀.symm.toAdjointable) := by
  intro S'
  refine Adjointable.ext fun v => ?_
  change U₀ (diagOp S.adj (Adjointable.id B (StdHilbert B)).adj
    (U₁.symm (U₁ (diagOp S (Adjointable.id B (StdHilbert B)) (U₀.symm v))))) - v = _
  rw [U₁.left_inv]
  conv_lhs => arg 2; rw [(U₀.right_inv v).symm]
  rw [← U₀.toAdjointable.map_sub]
  refine congrArg U₀.toAdjointable (directSum_ext ?_ ?_)
  · simp [diagOp, blockOp]
  · simp [diagOp, blockOp]

private lemma conj_diagOp_right_sub_id {B E₀ E₁ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [SMul Bᵐᵒᵖ E₀] [CStarModule Bᵐᵒᵖ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    (S : Adjointable B E₀ E₁)
    (U₀ : AdjointableEquiv B (DirectSumMod B E₀ (StdHilbert B)) (StdHilbert B))
    (U₁ : AdjointableEquiv B (DirectSumMod B E₁ (StdHilbert B)) (StdHilbert B)) :
    let S' := U₁.toAdjointable.comp ((diagOp S (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable)
    S'.comp S'.adj - Adjointable.id B (StdHilbert B) =
      U₁.toAdjointable.comp ((diagOp (S.comp S.adj - Adjointable.id B E₁) (0 : Adjointable B (StdHilbert B) (StdHilbert B))).comp U₁.symm.toAdjointable) := by
  intro S'
  refine Adjointable.ext fun v => ?_
  change U₁ (diagOp S (Adjointable.id B (StdHilbert B))
    (U₀.symm (U₀ (diagOp S.adj (Adjointable.id B (StdHilbert B)).adj (U₁.symm v))))) - v = _
  rw [U₀.left_inv]
  conv_lhs => arg 2; rw [(U₁.right_inv v).symm]
  rw [← U₁.toAdjointable.map_sub]
  refine congrArg U₁.toAdjointable (directSum_ext ?_ ?_)
  · simp [diagOp, blockOp]
  · simp [diagOp, blockOp]

private lemma diagOp_comp_apply_fst {B E₁ E₂ F₁ F₂ G₁ G₂ : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [SMul Bᵐᵒᵖ G₁] [CStarModule Bᵐᵒᵖ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [SMul Bᵐᵒᵖ G₂] [CStarModule Bᵐᵒᵖ G₂]
    (S₁ : Adjointable B F₁ G₁) (S₂ : Adjointable B F₂ G₂)
    (T₁ : Adjointable B E₁ F₁) (T₂ : Adjointable B E₂ F₂)
    (p : DirectSumMod B E₁ E₂) :
    diagOp S₁ S₂ (diagOp T₁ T₂ p) = diagOp (S₁.comp T₁) (S₂.comp T₂) p :=
  congrArg (fun T : Adjointable B (DirectSumMod B E₁ E₂) (DirectSumMod B G₁ G₂) => T p)
    (diagOp_comp_het S₁ S₂ T₁ T₂)

private lemma kasparov_selfAdj_zero {B E : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] (A F : Adjointable B E E) (hF : F.adj = F) :
    A.comp (F - F.adj) ∈ compactClosedStarIdeal B E := by
  have h0 : A.comp (F - F.adj) = 0 := by
    rw [hF, sub_self]; exact Adjointable.ext fun _ => A.map_zero
  rw [h0]; exact (compactClosedStarIdeal B E).zero_mem

private lemma kasparov_sq_sub_one_zero {B E : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] (A F : Adjointable B E E) (hF : F.comp F = Adjointable.id B E) :
    A.comp (F.comp F - Adjointable.id B E) ∈ compactClosedStarIdeal B E := by
  have h0 : A.comp (F.comp F - Adjointable.id B E) = 0 := by
    rw [hF, sub_self]; exact Adjointable.ext fun _ => A.map_zero
  rw [h0]; exact (compactClosedStarIdeal B E).zero_mem

private lemma isUnitary_partialIsom_right {R : Type*} [Ring R] [StarRing R]
    (β P : R) (hiso : star β * β = 1) (hrng : β * star β = P) (hP : IsStarProjection P) :
    (![![β, 1 - P], ![0, star β]] : Mat 2 R) ∈ unitary (Mat 2 R) := by
  have h1 : (1 - P) * β = 0 := by rw [sub_mul, one_mul, ← hrng, mul_assoc, hiso, mul_one, sub_self]
  have h2 : star β * (1 - P) = 0 := by
    have := congrArg star h1; rwa [star_mul, star_sub, star_one, hP.isSelfAdjoint.star_eq, star_zero] at this
  have h3 : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
  have h4 : star (1 - P) = 1 - P := hP.one_sub.isSelfAdjoint.star_eq
  let W : Mat 2 R := ![![β, 1 - P], ![0, star β]]
  have hW_star : star W = ![![star β, 0], ![1 - P, β]] := Matrix.ext fun i j => by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [W, h4]
  change W ∈ unitary (Mat 2 R)
  constructor
  · refine Matrix.ext fun i j => ?_
    change (star W * W) i j = (1 : Mat 2 R) i j
    rw [hW_star]
    change ∑ k : Fin 2, (![![star β, 0], ![1 - P, β]] : Mat 2 R) i k * W k j = (1 : Mat 2 R) i j
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.one_apply, hiso, hrng, h1, h2, h3]
  · refine Matrix.ext fun i j => ?_
    change (W * star W) i j = (1 : Mat 2 R) i j
    rw [hW_star]
    change ∑ k : Fin 2, W i k * (![![star β, 0], ![1 - P, β]] : Mat 2 R) k j = (1 : Mat 2 R) i j
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.one_apply, hiso, hrng, h1, h2, h3]

private lemma isUnitary_partialIsom_left {R : Type*} [Ring R] [StarRing R]
    (β Q : R) (hiso : star β * β = 1) (hrng : β * star β = Q) (hQ : IsStarProjection Q) :
    (![![star β, 0], ![1 - Q, β]] : Mat 2 R) ∈ unitary (Mat 2 R) := by
  let W : Mat 2 R := ![![β, 1 - Q], ![0, star β]]
  let W' : Mat 2 R := ![![star β, 0], ![1 - Q, β]]
  have hW : W ∈ unitary (Mat 2 R) := isUnitary_partialIsom_right β Q hiso hrng hQ
  have heq : W' = star W := Matrix.ext fun i j => by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [W, W', hQ.one_sub.isSelfAdjoint.star_eq]
  change W' ∈ unitary (Mat 2 R)
  rw [heq]; exact Unitary.star_mem hW

/-! ### Double C*-algebra and the difference element `diffK0` -/

section Double

/-- The double C*-algebra `D(A, I) = { (x, y) ∈ A × A | x - y ∈ range φ }` associated to an
injective `*-`homomorphism `φ : I →⋆ₙₐ[ℂ] A`. -/
def CStarDouble {I A : Type v} [NonUnitalCStarAlgebra I] [CStarAlgebra A]
    (φ : I →⋆ₙₐ[ℂ] A) : Type v :=
  { p : A × A // p.1 - p.2 ∈ Set.range φ }

namespace CStarDouble

variable {I A : Type v} [NonUnitalCStarAlgebra I] [CStarAlgebra A]
  {φ : I →⋆ₙₐ[ℂ] A}

lemma ext {p q : CStarDouble φ} (h1 : p.1.1 = q.1.1) (h2 : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

lemma isClosed_range_of_injective (hφ : Function.Injective φ) :
    IsClosed (Set.range φ) := by
  have hisom : Isometry φ := AddMonoidHomClass.isometry_of_norm φ
    (NonUnitalStarAlgHom.norm_map φ hφ)
  exact hisom.isClosedEmbedding.isClosed_range

instance : Zero (CStarDouble φ) := ⟨⟨(0, 0), 0, by simp⟩⟩
instance : One (CStarDouble φ) := ⟨⟨(1, 1), 0, by simp⟩⟩

instance : Add (CStarDouble φ) :=
  ⟨fun p q => ⟨p.1 + q.1, by
    obtain ⟨i, hi⟩ := p.2; obtain ⟨j, hj⟩ := q.2
    exact ⟨i + j, by
      rw [map_add, hi, hj]; change (p.1.1 - p.1.2) + (q.1.1 - q.1.2) = (p.1.1 + q.1.1) - (p.1.2 + q.1.2)
      abel⟩⟩⟩

instance : Neg (CStarDouble φ) :=
  ⟨fun p => ⟨-p.1, by
    obtain ⟨i, hi⟩ := p.2
    exact ⟨-i, by rw [map_neg, hi]; change -(p.1.1 - p.1.2) = -p.1.1 - -p.1.2; abel⟩⟩⟩

instance : Sub (CStarDouble φ) :=
  ⟨fun p q => ⟨p.1 - q.1, by
    obtain ⟨i, hi⟩ := p.2; obtain ⟨j, hj⟩ := q.2
    exact ⟨i - j, by
      rw [map_sub, hi, hj]; change (p.1.1 - p.1.2) - (q.1.1 - q.1.2) = (p.1.1 - q.1.1) - (p.1.2 - q.1.2)
      abel⟩⟩⟩

instance : SMul ℂ (CStarDouble φ) :=
  ⟨fun c p => ⟨c • p.1, by
    obtain ⟨i, hi⟩ := p.2
    exact ⟨c • i, by rw [map_smul, hi]; change c • (p.1.1 - p.1.2) = c • p.1.1 - c • p.1.2; rw [smul_sub]⟩⟩⟩

instance : Star (CStarDouble φ) :=
  ⟨fun p => ⟨star p.1, by
    obtain ⟨i, hi⟩ := p.2
    exact ⟨star i, by rw [map_star, hi]; change star (p.1.1 - p.1.2) = star p.1.1 - star p.1.2; rw [star_sub]⟩⟩⟩

/-- When `range φ` is a two-sided ideal of `A`, `CStarDouble φ` is closed under multiplication. -/
@[instance_reducible]
def mulOfIdeal (hideal : ∀ (a : A) (i : I), a * φ i ∈ Set.range φ ∧ φ i * a ∈ Set.range φ) :
    Mul (CStarDouble φ) :=
  ⟨fun p q => ⟨p.1 * q.1, by
    obtain ⟨i, hi⟩ := p.2; obtain ⟨j, hj⟩ := q.2
    obtain ⟨k₁, hk₁⟩ := (hideal p.1.1 j).1
    obtain ⟨k₂, hk₂⟩ := (hideal q.1.2 i).2
    refine ⟨k₁ + k₂, ?_⟩
    rw [map_add, hk₁, hk₂, hi, hj]
    change p.1.1 * (q.1.1 - q.1.2) + (p.1.1 - p.1.2) * q.1.2 = p.1.1 * q.1.1 - p.1.2 * q.1.2
    noncomm_ring⟩⟩

end CStarDouble

/-- A closed two-sided *-ideal embedding `φ : I →⋆ₙₐ[ℂ] A` into a unital C*-algebra `A`. -/
structure IdealEmbedding {I A : Type v} [NonUnitalCStarAlgebra I] [CStarAlgebra A]
    (φ : I →⋆ₙₐ[ℂ] A) : Prop where
  injective : Function.Injective φ
  mul_left_mem : ∀ (a : A) (i : I), a * φ i ∈ Set.range φ
  mul_right_mem : ∀ (i : I) (a : A), φ i * a ∈ Set.range φ

/-- The double C*-algebra equipped with its C*-algebra structure for an `IdealEmbedding`. -/
def DoubleAlg {I A : Type v} [NonUnitalCStarAlgebra I] [CStarAlgebra A]
    {φ : I →⋆ₙₐ[ℂ] A} (_hφ : IdealEmbedding φ) : Type v :=
  { p : A × A // p.1 - p.2 ∈ Set.range φ }

/-- The canonical ideal embedding `Unitization.inr : I →⋆ₙₐ[ℂ] Unitization ℂ I`. -/
lemma idealEmbedding_unitization (I : Type v) [NonUnitalCStarAlgebra I] :
    IdealEmbedding (Unitization.inrNonUnitalStarAlgHom ℂ I) where
  injective := Unitization.inr_injective
  mul_left_mem a i := by
    cases a using Unitization.ind with
    | inl_add_inr c b =>
      exact ⟨c • i + b * i, by
        simp only [Unitization.inrNonUnitalStarAlgHom_apply, map_add, map_mul, add_mul,
          Unitization.inl_mul_inr]⟩
  mul_right_mem i a := by
    cases a using Unitization.ind with
    | inl_add_inr c b =>
      exact ⟨c • i + i * b, by
        simp only [Unitization.inrNonUnitalStarAlgHom_apply, map_add, map_mul, mul_add,
          Unitization.inr_mul_inl]⟩

/-- The canonical ideal embedding `compactIncl : CompactOps B E →⋆ₙₐ[ℂ] Adjointable B E E`. -/
lemma idealEmbedding_compactIncl {B E : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] :
    IdealEmbedding (compactIncl B E) where
  injective := compactIncl_injective
  mul_left_mem T K := ⟨⟨T.comp K.1, (compactClosedStarIdeal B E).mul_mem_left T K.2⟩, rfl⟩
  mul_right_mem K T := ⟨⟨K.1.comp T, (compactClosedStarIdeal B E).mul_mem_right K.2 T⟩, rfl⟩

namespace DoubleAlg

variable {I A : Type v} [NonUnitalCStarAlgebra I] [CStarAlgebra A]
  {φ : I →⋆ₙₐ[ℂ] A} {hφ : IdealEmbedding φ}

/-- The carrier subalgebra inside `A × A`, kept private so `DoubleAlg hφ` carries a single
flat `CStarAlgebra` instance without `StarSubalgebra` instance diamonds. -/
def starSubalgebra (hφ : IdealEmbedding φ) : StarSubalgebra ℂ (A × A) where
  carrier := { p : A × A | p.1 - p.2 ∈ Set.range φ }
  mul_mem' := fun {p q} hp hq => by
    obtain ⟨i, hi⟩ := hp; obtain ⟨j, hj⟩ := hq
    obtain ⟨k₁, hk₁⟩ := hφ.mul_left_mem p.1 j
    obtain ⟨k₂, hk₂⟩ := hφ.mul_right_mem i q.2
    exact ⟨k₁ + k₂, by
      rw [map_add, hk₁, hk₂, hi, hj]
      change p.1 * (q.1 - q.2) + (p.1 - p.2) * q.2 = p.1 * q.1 - p.2 * q.2
      noncomm_ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun {p q} hp hq => by
    obtain ⟨i, hi⟩ := hp; obtain ⟨j, hj⟩ := hq
    exact ⟨i + j, by rw [map_add, hi, hj]; change (p.1 - p.2) + (q.1 - q.2) = (p.1 + q.1) - (p.2 + q.2); abel⟩
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' c := ⟨0, by
    rw [map_zero]
    show (0 : A) = algebraMap ℂ A c - algebraMap ℂ A c
    exact (sub_self _).symm⟩
  star_mem' := fun {p} hp => by
    obtain ⟨i, hi⟩ := hp
    exact ⟨star i, by rw [map_star, hi]; exact star_sub p.1 p.2⟩

instance isClosed_starSubalgebra (hφ : IdealEmbedding φ) :
    IsClosed (starSubalgebra hφ : Set (A × A)) := by
  have hc : IsClosed (Set.range φ) := CStarDouble.isClosed_range_of_injective hφ.injective
  exact hc.preimage (continuous_fst.sub continuous_snd)

noncomputable instance instCStarAlgebra (hφ : IdealEmbedding φ) : CStarAlgebra (DoubleAlg hφ) :=
  inferInstanceAs (CStarAlgebra (starSubalgebra hφ))

noncomputable instance instStarModule (hφ : IdealEmbedding φ) : StarModule ℂ (DoubleAlg hφ) :=
  inferInstanceAs (StarModule ℂ (DoubleAlg hφ))

lemma ext {p q : DoubleAlg hφ} (h1 : p.1.1 = q.1.1) (h2 : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

@[simp] lemma coe_zero : (0 : DoubleAlg hφ).1 = (0 : A × A) := rfl
@[simp] lemma coe_one : (1 : DoubleAlg hφ).1 = (1 : A × A) := rfl
@[simp] lemma coe_add (p q : DoubleAlg hφ) : (p + q).1 = p.1 + q.1 := rfl
@[simp] lemma coe_sub (p q : DoubleAlg hφ) : (p - q).1 = p.1 - q.1 := rfl
@[simp] lemma coe_neg (p : DoubleAlg hφ) : (-p).1 = -p.1 := rfl
@[simp] lemma coe_mul (p q : DoubleAlg hφ) : (p * q).1 = p.1 * q.1 := rfl
@[simp] lemma coe_smul (c : ℂ) (p : DoubleAlg hφ) : (c • p).1 = c • p.1 := rfl
@[simp] lemma coe_star (p : DoubleAlg hφ) : (star p).1 = star p.1 := rfl

@[simp] lemma coe_sum {ι : Type*} (s : Finset ι) (f : ι → DoubleAlg hφ) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Left inclusion `I →⋆ₙₐ[ℂ] DoubleAlg hφ`, `i ↦ (φ i, 0)`. -/
def inlHom (hφ : IdealEmbedding φ) : I →⋆ₙₐ[ℂ] DoubleAlg hφ where
  toFun i := ⟨(φ i, 0), ⟨i, by simp⟩⟩
  map_smul' c i := Subtype.ext (Prod.ext (map_smul φ c i) (by change (0 : A) = c • 0; simp))
  map_zero' := Subtype.ext (Prod.ext (map_zero φ) rfl)
  map_add' i j := Subtype.ext (Prod.ext (map_add φ i j) (by change (0 : A) = 0 + 0; simp))
  map_mul' i j := Subtype.ext (Prod.ext (map_mul φ i j) (by change (0 : A) = 0 * 0; simp))
  map_star' i := Subtype.ext (Prod.ext (map_star φ i) (by change (0 : A) = star 0; simp))

/-- Second projection `DoubleAlg hφ →⋆ₙₐ[ℂ] A`, `(x, y) ↦ y`. -/
def sndHom (hφ : IdealEmbedding φ) : DoubleAlg hφ →⋆ₙₐ[ℂ] A where
  toFun p := p.1.2
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Diagonal splitting `A →⋆ₙₐ[ℂ] DoubleAlg hφ`, `a ↦ (a, a)`. -/
def diagHom (hφ : IdealEmbedding φ) : A →⋆ₙₐ[ℂ] DoubleAlg hφ where
  toFun a := ⟨(a, a), ⟨0, by simp⟩⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

lemma inlHom_injective (hφ : IdealEmbedding φ) : Function.Injective (inlHom hφ) :=
  fun _ _ h => hφ.injective (congrArg (fun p : DoubleAlg hφ => p.1.1) h)

lemma sndHom_surjective (hφ : IdealEmbedding φ) : Function.Surjective (sndHom hφ) :=
  fun a => ⟨diagHom hφ a, rfl⟩

lemma exact_inl_snd (hφ : IdealEmbedding φ) : Function.Exact (inlHom hφ) (sndHom hφ) := by
  intro p
  constructor
  · intro hp
    have hy : p.1.2 = 0 := hp
    obtain ⟨i, hi⟩ := p.2
    rw [hy, sub_zero] at hi
    exact ⟨i, Subtype.ext (Prod.ext hi hy.symm)⟩
  · rintro ⟨i, rfl⟩; rfl

lemma snd_comp_diag (hφ : IdealEmbedding φ) :
    (sndHom hφ).comp (diagHom hφ) = NonUnitalStarAlgHom.id ℂ A := by
  ext a; rfl

lemma exists_unique_splitProj (hφ : IdealEmbedding φ) (z : K0 (DoubleAlg hφ)) :
    ∃! x : K0 I, K0.map (inlHom hφ) x = z - K0.map (diagHom hφ) (K0.map (sndHom hφ) z) := by
  have hex := K0.halfExact (inlHom_injective hφ) (sndHom_surjective hφ) (exact_inl_snd hφ)
  have hinj := K0.map_injective_of_splitExact (inlHom_injective hφ) (exact_inl_snd hφ) (snd_comp_diag hφ)
  have hker : K0.map (sndHom hφ) (z - K0.map (diagHom hφ) (K0.map (sndHom hφ) z)) = 0 := by
    rw [map_sub, ← AddMonoidHom.comp_apply, ← K0.map_comp, snd_comp_diag, K0.map_id,
      AddMonoidHom.id_apply, sub_self]
  obtain ⟨x, hx⟩ := (hex _).mp hker
  exact ⟨x, hx, fun y hy => hinj (hy.trans hx.symm)⟩

noncomputable def splitProjFun (hφ : IdealEmbedding φ) (z : K0 (DoubleAlg hφ)) : K0 I :=
  Classical.choose (exists_unique_splitProj hφ z)

lemma splitProjFun_spec (hφ : IdealEmbedding φ) (z : K0 (DoubleAlg hφ)) :
    K0.map (inlHom hφ) (splitProjFun hφ z) = z - K0.map (diagHom hφ) (K0.map (sndHom hφ) z) :=
  (Classical.choose_spec (exists_unique_splitProj hφ z)).1

/-- Canonical splitting projection `K₀(D(A, I)) →+ K₀(I)`. -/
lemma splitProjFun_zero (hφ : IdealEmbedding φ) : splitProjFun hφ 0 = 0 := by
  have hinj := K0.map_injective_of_splitExact (inlHom_injective hφ) (exact_inl_snd hφ) (snd_comp_diag hφ)
  apply hinj
  have h1 := splitProjFun_spec hφ 0
  rw [map_zero, map_zero, sub_zero] at h1
  exact h1.trans (map_zero _).symm

lemma splitProjFun_add (hφ : IdealEmbedding φ) (z₁ z₂ : K0 (DoubleAlg hφ)) :
    splitProjFun hφ (z₁ + z₂) = splitProjFun hφ z₁ + splitProjFun hφ z₂ := by
  have hinj := K0.map_injective_of_splitExact (inlHom_injective hφ) (exact_inl_snd hφ) (snd_comp_diag hφ)
  apply hinj
  calc K0.map (inlHom hφ) (splitProjFun hφ (z₁ + z₂))
      = (z₁ + z₂) - K0.map (diagHom hφ) (K0.map (sndHom hφ) (z₁ + z₂)) := splitProjFun_spec hφ _
    _ = (z₁ + z₂) - K0.map (diagHom hφ) (K0.map (sndHom hφ) z₁ + K0.map (sndHom hφ) z₂) := by
          rw [(K0.map (sndHom hφ)).map_add]
    _ = (z₁ + z₂) - (K0.map (diagHom hφ) (K0.map (sndHom hφ) z₁) +
          K0.map (diagHom hφ) (K0.map (sndHom hφ) z₂)) := by
          rw [(K0.map (diagHom hφ)).map_add]
    _ = (z₁ - K0.map (diagHom hφ) (K0.map (sndHom hφ) z₁)) +
          (z₂ - K0.map (diagHom hφ) (K0.map (sndHom hφ) z₂)) := by abel
    _ = K0.map (inlHom hφ) (splitProjFun hφ z₁) + K0.map (inlHom hφ) (splitProjFun hφ z₂) := by
          rw [← splitProjFun_spec hφ z₁, ← splitProjFun_spec hφ z₂]
    _ = K0.map (inlHom hφ) (splitProjFun hφ z₁ + splitProjFun hφ z₂) :=
          ((K0.map (inlHom hφ)).map_add _ _).symm

/-- Canonical splitting projection `K₀(D(A, I)) →+ K₀(I)`. -/
noncomputable def splitProj (hφ : IdealEmbedding φ) : K0 (DoubleAlg hφ) →+ K0 I where
  toFun := splitProjFun hφ
  map_zero' := splitProjFun_zero hφ
  map_add' := splitProjFun_add hφ

lemma map_inl_splitProj (hφ : IdealEmbedding φ) (z : K0 (DoubleAlg hφ)) :
    K0.map (inlHom hφ) (splitProj hφ z) = z - K0.map (diagHom hφ) (K0.map (sndHom hφ) z) :=
  splitProjFun_spec hφ z

lemma splitProj_inl (hφ : IdealEmbedding φ) (x : K0 I) :
    splitProj hφ (K0.map (inlHom hφ) x) = x := by
  have hinj := K0.map_injective_of_splitExact (inlHom_injective hφ) (exact_inl_snd hφ) (snd_comp_diag hφ)
  apply hinj
  rw [map_inl_splitProj]
  have h0 : K0.map (sndHom hφ) (K0.map (inlHom hφ) x) = 0 :=
    ((K0.halfExact (inlHom_injective hφ) (sndHom_surjective hφ) (exact_inl_snd hφ)) _).mpr ⟨x, rfl⟩
  rw [h0, map_zero, sub_zero]

lemma splitProj_diag (hφ : IdealEmbedding φ) (y : K0 A) :
    splitProj hφ (K0.map (diagHom hφ) y) = 0 := by
  have hinj := K0.map_injective_of_splitExact (inlHom_injective hφ) (exact_inl_snd hφ) (snd_comp_diag hφ)
  apply hinj
  have hsnd : K0.map (sndHom hφ) (K0.map (diagHom hφ) y) = y := by
    rw [← AddMonoidHom.comp_apply, ← K0.map_comp, snd_comp_diag, K0.map_id, AddMonoidHom.id_apply]
  rw [map_inl_splitProj, map_zero, hsnd, sub_self]

lemma isStarProjection_mat_double (hφ : IdealEmbedding φ) {n : ℕ}
    (P : Mat n (DoubleAlg hφ)) (p q : Mat n A)
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h1 : ∀ i j, (P i j).1.1 = p i j) (h2 : ∀ i j, (P i j).1.2 = q i j) :
    IsStarProjection P := by
  refine ⟨Matrix.ext fun i j => Subtype.ext ?_, Matrix.ext fun i j => Subtype.ext ?_⟩
  · simp only [Matrix.mul_apply, coe_sum, coe_mul]
    exact Prod.ext
      (by
        rw [Prod.fst_sum, h1 i j]
        have h := congrFun (congrFun hp.isIdempotentElem.eq i) j
        simp only [Matrix.mul_apply] at h
        rw [← h]; exact Finset.sum_congr rfl fun k _ => by rw [Prod.fst_mul, h1 i k, h1 k j])
      (by
        rw [Prod.snd_sum, h2 i j]
        have h := congrFun (congrFun hq.isIdempotentElem.eq i) j
        simp only [Matrix.mul_apply] at h
        rw [← h]; exact Finset.sum_congr rfl fun k _ => by rw [Prod.snd_mul, h2 i k, h2 k j])
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, coe_star]
    exact Prod.ext
      (by
        rw [h1 i j]
        have h := congrFun (congrFun hp.isSelfAdjoint.star_eq i) j
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at h
        exact (congrArg star (h1 j i)).trans h)
      (by
        rw [h2 i j]
        have h := congrFun (congrFun hq.isSelfAdjoint.star_eq i) j
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at h
        exact (congrArg star (h2 j i)).trans h)

/-- The **difference element** `[p, q]₀ ∈ K₀(I)` associated to two projections `p, q ∈ M_n(A)`
whose difference lies entrywise in `range φ`. -/
noncomputable def diffK0 (hφ : IdealEmbedding φ) {n : ℕ}
    (p q : Mat n A) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ∀ i j : Fin n, p i j - q i j ∈ Set.range φ) : K0 I :=
  let P : Mat n (DoubleAlg hφ) := fun i j => ⟨(p i j, q i j), hpq i j⟩
  let Q : Mat n (DoubleAlg hφ) := fun i j => ⟨(q i j, q i j), ⟨0, by simp⟩⟩
  have hP : IsStarProjection P := isStarProjection_mat_double hφ P p q hp hq (fun _ _ => rfl) (fun _ _ => rfl)
  have hQ : IsStarProjection Q := isStarProjection_mat_double hφ Q q q hq hq (fun _ _ => rfl) (fun _ _ => rfl)
  splitProj hφ ((K0.equivK0Unital (DoubleAlg hφ)).symm
    (K0Unital.classOf P hP - K0Unital.classOf Q hQ))

lemma diffK0_swap (hφ : IdealEmbedding φ) {n : ℕ}
    (p q : Mat n A) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ∀ i j : Fin n, p i j - q i j ∈ Set.range φ) :
    diffK0 hφ q p hq hp (fun i j => by
      obtain ⟨k, hk⟩ := hpq i j
      exact ⟨-k, by rw [map_neg, hk]; abel⟩) = -diffK0 hφ p q hp hq hpq := by
  let swapD : DoubleAlg hφ →⋆ₐ[ℂ] DoubleAlg hφ :=
    { toFun := fun x => ⟨(x.1.2, x.1.1), by
        obtain ⟨k, hk⟩ := x.2
        exact ⟨-k, by rw [map_neg, hk]; change -(x.1.1 - x.1.2) = x.1.2 - x.1.1; abel⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (Prod.ext rfl rfl)
      map_star' := fun _ => rfl }
  have hsp : ∀ z : K0 (DoubleAlg hφ),
      splitProj hφ (K0.map swapD.toNonUnitalStarAlgHom z) = -splitProj hφ z := fun z => by
    let x := splitProj hφ z
    let y := K0.map (sndHom hφ) z
    have hz : z = K0.map (inlHom hφ) x + K0.map (diagHom hφ) y :=
      eq_add_of_sub_eq (map_inl_splitProj hφ z).symm
    have hswap_diag : swapD.toNonUnitalStarAlgHom.comp (diagHom hφ) = diagHom hφ :=
      NonUnitalStarAlgHom.ext fun _ => Subtype.ext (Prod.ext rfl rfl)
    have hswap_inl : ∀ w : K0 I,
        splitProj hφ (K0.map swapD.toNonUnitalStarAlgHom (K0.map (inlHom hφ) w)) = -w := fun w => by
      -- Factor through `0 → I →[ι₁] I × I →[π₂] I → 0` split by `ι₂`
      let ι₁ : I →⋆ₙₐ[ℂ] I × I :=
        { toFun := fun i => (i, 0), map_smul' := fun c i => by ext <;> simp,
          map_zero' := rfl, map_add' := fun _ _ => by ext <;> simp,
          map_mul' := fun _ _ => by ext <;> simp, map_star' := fun _ => by ext <;> simp }
      let ι₂ : I →⋆ₙₐ[ℂ] I × I :=
        { toFun := fun i => (0, i), map_smul' := fun c i => by ext <;> simp,
          map_zero' := rfl, map_add' := fun _ _ => by ext <;> simp,
          map_mul' := fun _ _ => by ext <;> simp, map_star' := fun _ => by ext <;> simp }
      let π₁ : I × I →⋆ₙₐ[ℂ] I :=
        { toFun := Prod.fst, map_smul' := fun _ _ => rfl, map_zero' := rfl,
          map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl, map_star' := fun _ => rfl }
      let π₂ : I × I →⋆ₙₐ[ℂ] I :=
        { toFun := Prod.snd, map_smul' := fun _ _ => rfl, map_zero' := rfl,
          map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl, map_star' := fun _ => rfl }
      let diagI : I →⋆ₙₐ[ℂ] I × I :=
        { toFun := fun i => (i, i), map_smul' := fun _ _ => rfl, map_zero' := rfl,
          map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl, map_star' := fun _ => rfl }
      let μ : I × I →⋆ₙₐ[ℂ] DoubleAlg hφ :=
        { toFun := fun ab => ⟨(φ ab.1, φ ab.2), ⟨ab.1 - ab.2, map_sub φ _ _⟩⟩
          map_smul' := fun c ab => Subtype.ext (Prod.ext (map_smul φ c _) (map_smul φ c _))
          map_zero' := Subtype.ext (Prod.ext (map_zero φ) (map_zero φ))
          map_add' := fun a b => Subtype.ext (Prod.ext (map_add φ _ _) (map_add φ _ _))
          map_mul' := fun a b => Subtype.ext (Prod.ext (map_mul φ _ _) (map_mul φ _ _))
          map_star' := fun a => Subtype.ext (Prod.ext (map_star φ _) (map_star φ _)) }
      have hι₁_inj : Function.Injective ι₁ := fun _ _ h => congrArg Prod.fst h
      have hπ₂_surj : Function.Surjective π₂ := fun b => ⟨(0, b), rfl⟩
      have hexI : Function.Exact ι₁ π₂ := fun ab =>
        ⟨fun h => ⟨ab.1, Prod.ext rfl h.symm⟩, by rintro ⟨a, rfl⟩; rfl⟩
      have hker : K0.map π₂ (K0.map diagI w - K0.map ι₂ w) = 0 := by
        rw [(K0.map π₂).map_sub, ← AddMonoidHom.comp_apply, ← K0.map_comp, ← AddMonoidHom.comp_apply, ← K0.map_comp]
        have h1 : π₂.comp diagI = NonUnitalStarAlgHom.id ℂ I := NonUnitalStarAlgHom.ext fun _ => rfl
        have h2 : π₂.comp ι₂ = NonUnitalStarAlgHom.id ℂ I := NonUnitalStarAlgHom.ext fun _ => rfl
        rw [h1, h2, sub_self]
      obtain ⟨w₁, hw₁⟩ := ((K0.halfExact hι₁_inj hπ₂_surj hexI) _).mp hker
      have hw₁_eq : w₁ = w := by
        have h := congrArg (K0.map π₁) hw₁
        rw [(K0.map π₁).map_sub, ← AddMonoidHom.comp_apply, ← K0.map_comp, ← AddMonoidHom.comp_apply, ← K0.map_comp,
          ← AddMonoidHom.comp_apply, ← K0.map_comp] at h
        have h1 : π₁.comp ι₁ = NonUnitalStarAlgHom.id ℂ I := NonUnitalStarAlgHom.ext fun _ => rfl
        have h2 : π₁.comp diagI = NonUnitalStarAlgHom.id ℂ I := NonUnitalStarAlgHom.ext fun _ => rfl
        have h3 : π₁.comp ι₂ = 0 := NonUnitalStarAlgHom.ext fun _ => rfl
        rw [h1, h2, h3, K0.map_id, K0.map_zero, AddMonoidHom.id_apply, AddMonoidHom.id_apply,
          AddMonoidHom.zero_apply, sub_zero] at h
        exact h
      rw [hw₁_eq] at hw₁
      have hdecomp : K0.map diagI w = K0.map ι₁ w + K0.map ι₂ w := eq_add_of_sub_eq hw₁.symm
      have hμ := congrArg (fun u => splitProj hφ (K0.map μ u)) hdecomp
      rw [(K0.map μ).map_add, (splitProj hφ).map_add] at hμ
      have hcomp_eq : ∀ {X Y Z : Type v} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
          [NonUnitalCStarAlgebra Z] (g : Y →⋆ₙₐ[ℂ] Z) (f : X →⋆ₙₐ[ℂ] Y) (u : K0 X),
          K0.map g (K0.map f u) = K0.map (g.comp f) u :=
        fun g f u => (congrFun (congrArg DFunLike.coe (K0.map_comp g f)) u).symm
      have hL : splitProj hφ (K0.map μ (K0.map diagI w)) = 0 := by
        have h1 : K0.map μ (K0.map diagI w) = K0.map (diagHom hφ) (K0.map φ w) :=
          (hcomp_eq μ diagI w).trans
            ((congrFun (congrArg DFunLike.coe (congrArg K0.map
              (NonUnitalStarAlgHom.ext fun _ => rfl : μ.comp diagI = (diagHom hφ).comp φ))) w).trans
              (hcomp_eq (diagHom hφ) φ w).symm)
        rw [h1, splitProj_diag]
      have hR1 : splitProj hφ (K0.map μ (K0.map ι₁ w)) = w := by
        have h1 : K0.map μ (K0.map ι₁ w) = K0.map (inlHom hφ) w :=
          (hcomp_eq μ ι₁ w).trans
            (congrFun (congrArg DFunLike.coe (congrArg K0.map
              (NonUnitalStarAlgHom.ext fun _ => Subtype.ext (Prod.ext rfl (map_zero φ)) :
                μ.comp ι₁ = inlHom hφ))) w)
        rw [h1, splitProj_inl]
      have hR2 : splitProj hφ (K0.map μ (K0.map ι₂ w)) =
          splitProj hφ (K0.map swapD.toNonUnitalStarAlgHom (K0.map (inlHom hφ) w)) := by
        have h1 : K0.map μ (K0.map ι₂ w) = K0.map swapD.toNonUnitalStarAlgHom (K0.map (inlHom hφ) w) :=
          (hcomp_eq μ ι₂ w).trans
            ((congrFun (congrArg DFunLike.coe (congrArg K0.map
              (NonUnitalStarAlgHom.ext fun _ => Subtype.ext (Prod.ext (map_zero φ) rfl) :
                μ.comp ι₂ = swapD.toNonUnitalStarAlgHom.comp (inlHom hφ)))) w).trans
              (hcomp_eq swapD.toNonUnitalStarAlgHom (inlHom hφ) w).symm)
        rw [h1]
      rw [hL, hR1, hR2] at hμ
      exact eq_neg_of_add_eq_zero_right hμ.symm
    nth_rw 1 [hz]
    rw [(K0.map swapD.toNonUnitalStarAlgHom).map_add, (splitProj hφ).map_add, hswap_inl,
      show K0.map swapD.toNonUnitalStarAlgHom (K0.map (diagHom hφ) y) = K0.map (diagHom hφ) y by
        rw [← AddMonoidHom.comp_apply, ← K0.map_comp, hswap_diag],
      splitProj_diag, add_zero]
  dsimp only [diffK0]
  have hqp : ∀ i j : Fin n, q i j - p i j ∈ Set.range φ := fun i j => by
    obtain ⟨k, hk⟩ := hpq i j
    exact ⟨-k, by rw [map_neg, hk]; abel⟩
  let Ppq : Mat n (DoubleAlg hφ) := fun i j => ⟨(p i j, q i j), hpq i j⟩
  let Qqq : Mat n (DoubleAlg hφ) := fun i j => ⟨(q i j, q i j), ⟨0, by simp⟩⟩
  let Pqp : Mat n (DoubleAlg hφ) := fun i j => ⟨(q i j, p i j), hqp i j⟩
  let Ppp : Mat n (DoubleAlg hφ) := fun i j => ⟨(p i j, p i j), ⟨0, by simp⟩⟩
  have hPpq : IsStarProjection Ppq := isStarProjection_mat_double hφ Ppq p q hp hq (fun _ _ => rfl) (fun _ _ => rfl)
  have hQqq : IsStarProjection Qqq := isStarProjection_mat_double hφ Qqq q q hq hq (fun _ _ => rfl) (fun _ _ => rfl)
  have hPqp : IsStarProjection Pqp := isStarProjection_mat_double hφ Pqp q p hq hp (fun _ _ => rfl) (fun _ _ => rfl)
  have hPpp : IsStarProjection Ppp := isStarProjection_mat_double hφ Ppp p p hp hp (fun _ _ => rfl) (fun _ _ => rfl)
  have h1 : splitProj hφ ((K0.equivK0Unital (DoubleAlg hφ)).symm
      (K0Unital.classOf Pqp hPqp - K0Unital.classOf Ppp hPpp)) =
      splitProj hφ (K0.map swapD.toNonUnitalStarAlgHom
        ((K0.equivK0Unital (DoubleAlg hφ)).symm
          (K0Unital.classOf Ppq hPpq - K0Unital.classOf Qqq hQqq))) := by
    have hmap : (K0.equivK0Unital (DoubleAlg hφ))
        (K0.map swapD.toNonUnitalStarAlgHom ((K0.equivK0Unital (DoubleAlg hφ)).symm
          (K0Unital.classOf Ppq hPpq - K0Unital.classOf Qqq hQqq))) =
        K0Unital.classOf Pqp hPqp - K0Unital.classOf Qqq hQqq := by
      have h := K0.equivK0Unital_naturality swapD
        ((K0.equivK0Unital (DoubleAlg hφ)).symm
          (K0Unital.classOf Ppq hPpq - K0Unital.classOf Qqq hQqq))
      rw [AddEquiv.apply_symm_apply, (K0Unital.map swapD).map_sub, K0Unital.map_classOf, K0Unital.map_classOf] at h
      exact h
    rw [← (K0.equivK0Unital (DoubleAlg hφ)).symm_apply_eq.mpr hmap.symm]
    have hzero : splitProj hφ ((K0.equivK0Unital (DoubleAlg hφ)).symm
        (K0Unital.classOf Qqq hQqq - K0Unital.classOf Ppp hPpp)) = 0 := by
      have hdiag : (K0.equivK0Unital (DoubleAlg hφ)).symm
          (K0Unital.classOf Qqq hQqq - K0Unital.classOf Ppp hPpp) =
          K0.map (diagHom hφ) ((K0.equivK0Unital A).symm
            (K0Unital.classOf q hq - K0Unital.classOf p hp)) := by
        apply (K0.equivK0Unital (DoubleAlg hφ)).injective
        rw [AddEquiv.apply_symm_apply]
        let dHom : A →⋆ₐ[ℂ] DoubleAlg hφ :=
          { (diagHom hφ).toNonUnitalAlgHom with
            map_one' := rfl
            commutes' := fun _ => rfl
            map_star' := fun _ => rfl }
        have hn := K0.equivK0Unital_naturality dHom
          ((K0.equivK0Unital A).symm (K0Unital.classOf q hq - K0Unital.classOf p hp))
        rw [AddEquiv.apply_symm_apply, (K0Unital.map dHom).map_sub, K0Unital.map_classOf, K0Unital.map_classOf] at hn
        exact hn.symm
      rw [hdiag, splitProj_diag]
    rw [show K0Unital.classOf Pqp hPqp - K0Unital.classOf Ppp hPpp =
        (K0Unital.classOf Pqp hPqp - K0Unital.classOf Qqq hQqq) +
        (K0Unital.classOf Qqq hQqq - K0Unital.classOf Ppp hPpp) by abel,
      (K0.equivK0Unital (DoubleAlg hφ)).symm.map_add, (splitProj hφ).map_add, hzero, add_zero]
  exact h1.trans (hsp ((K0.equivK0Unital (DoubleAlg hφ)).symm
    (K0Unital.classOf Ppq hPpq - K0Unital.classOf Qqq hQqq)))

lemma diffK0_one_sub (hφ : IdealEmbedding φ) {n : ℕ}
    (p q : Mat n A) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ∀ i j : Fin n, p i j - q i j ∈ Set.range φ) :
    diffK0 hφ (1 - p) (1 - q) hp.one_sub hq.one_sub (fun i j => by
      obtain ⟨k, hk⟩ := hpq i j
      exact ⟨-k, by rw [map_neg, hk]; change -(p i j - q i j) = (1 - p) i j - (1 - q) i j; simp⟩) =
    -diffK0 hφ p q hp hq hpq := by
  let P : Mat n (DoubleAlg hφ) := fun i j => ⟨(p i j, q i j), hpq i j⟩
  let Q : Mat n (DoubleAlg hφ) := fun i j => ⟨(q i j, q i j), ⟨0, by simp⟩⟩
  have hP : IsStarProjection P := isStarProjection_mat_double hφ P p q hp hq (fun _ _ => rfl) (fun _ _ => rfl)
  have hQ : IsStarProjection Q := isStarProjection_mat_double hφ Q q q hq hq (fun _ _ => rfl) (fun _ _ => rfl)
  have h1 := K0Unital.classOf_add_one_sub P hP
  have h2 := K0Unital.classOf_add_one_sub Q hQ
  have heq : K0Unital.classOf (1 - P) hP.one_sub - K0Unital.classOf (1 - Q) hQ.one_sub =
      -(K0Unital.classOf P hP - K0Unital.classOf Q hQ) := by
    have : K0Unital.classOf P hP + K0Unital.classOf (1 - P) hP.one_sub =
        K0Unital.classOf Q hQ + K0Unital.classOf (1 - Q) hQ.one_sub := h1.trans h2.symm
    exact eq_neg_of_add_eq_zero_left (by
      have h3 : (K0Unital.classOf (1 - P) hP.one_sub + K0Unital.classOf P hP) -
          (K0Unital.classOf (1 - Q) hQ.one_sub + K0Unital.classOf Q hQ) = 0 := by
        rw [add_comm (K0Unital.classOf (1 - P) hP.one_sub),
            add_comm (K0Unital.classOf (1 - Q) hQ.one_sub), this, sub_self]
      rw [← h3, sub_add_sub_comm])
  dsimp only [diffK0]
  have hP1m : ∀ i j, (1 - p) i j - (1 - q) i j ∈ Set.range φ := fun i j => by
    obtain ⟨k, hk⟩ := hpq i j
    exact ⟨-k, by rw [map_neg, hk]; change -(p i j - q i j) = (1 - p) i j - (1 - q) i j; simp⟩
  let P1 : Mat n (DoubleAlg hφ) := fun i j => ⟨((1 - p) i j, (1 - q) i j), hP1m i j⟩
  let Q1 : Mat n (DoubleAlg hφ) := fun i j => ⟨((1 - q) i j, (1 - q) i j), ⟨0, by simp⟩⟩
  have hP' : P1 = (1 : Mat n (DoubleAlg hφ)) - P :=
    Matrix.ext fun i j => ext
      (by change (1 : Mat n A) i j - p i j = ((1 : Mat n (DoubleAlg hφ)) i j - P i j).1.1
          rw [coe_sub]; by_cases h : i = j <;> simp [Matrix.one_apply, h, P])
      (by change (1 : Mat n A) i j - q i j = ((1 : Mat n (DoubleAlg hφ)) i j - P i j).1.2
          rw [coe_sub]; by_cases h : i = j <;> simp [Matrix.one_apply, h, P])
  have hQ' : Q1 = (1 : Mat n (DoubleAlg hφ)) - Q :=
    Matrix.ext fun i j => ext
      (by change (1 : Mat n A) i j - q i j = ((1 : Mat n (DoubleAlg hφ)) i j - Q i j).1.1
          rw [coe_sub]; by_cases h : i = j <;> simp [Matrix.one_apply, h, Q])
      (by change (1 : Mat n A) i j - q i j = ((1 : Mat n (DoubleAlg hφ)) i j - Q i j).1.2
          rw [coe_sub]; by_cases h : i = j <;> simp [Matrix.one_apply, h, Q])
  have hcl : K0Unital.classOf P1 (isStarProjection_mat_double hφ P1 (1 - p) (1 - q) hp.one_sub hq.one_sub (fun _ _ => rfl) (fun _ _ => rfl)) -
      K0Unital.classOf Q1 (isStarProjection_mat_double hφ Q1 (1 - q) (1 - q) hq.one_sub hq.one_sub (fun _ _ => rfl) (fun _ _ => rfl)) =
      -(K0Unital.classOf P hP - K0Unital.classOf Q hQ) := by
    rw [k0ClassOf_congr (hq := hP.one_sub) hP', k0ClassOf_congr (hq := hQ.one_sub) hQ']
    exact heq
  rw [← (splitProj hφ).map_neg, ← (K0.equivK0Unital (DoubleAlg hφ)).symm.map_neg]
  exact congrArg (splitProj hφ) (congrArg (K0.equivK0Unital (DoubleAlg hφ)).symm hcl)

lemma diffK0_self (hφ : IdealEmbedding φ) {n : ℕ} (q : Mat n A) (hq : IsStarProjection q) :
    diffK0 hφ q q hq hq (fun _ _ => ⟨0, by simp⟩) = 0 := by
  dsimp only [diffK0]
  rw [sub_self, map_zero, map_zero]

lemma diffK0_conj_unitary (hφ : IdealEmbedding φ) {n : ℕ}
    (p q : Mat n A) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ∀ i j : Fin n, p i j - q i j ∈ Set.range φ)
    (u : unitary (Mat n A)) :
    diffK0 hφ (u.1 * p * star u.1) (u.1 * q * star u.1)
      (isStarProjection_conj_unitary hp u)
      (isStarProjection_conj_unitary hq u)
      (fun i j => by
        have : u.1 * p * star u.1 - u.1 * q * star u.1 = u.1 * (p - q) * star u.1 := by noncomm_ring
        rw [show (u.1 * p * star u.1) i j - (u.1 * q * star u.1) i j =
            (u.1 * (p - q) * star u.1) i j from congrFun (congrFun this i) j]
        simp only [Matrix.mul_apply]
        have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → A),
            (∀ k ∈ s, f k ∈ Set.range φ) → ∑ k ∈ s, f k ∈ Set.range φ := by
          intro s f hf
          induction s using Finset.cons_induction with
          | empty => exact ⟨0, by simp⟩
          | cons a s ha ih =>
            rw [Finset.sum_cons]
            obtain ⟨i₁, hi₁⟩ := hf a (Finset.mem_cons_self a s)
            obtain ⟨i₂, hi₂⟩ := ih fun k hk => hf k (Finset.mem_cons_of_mem hk)
            exact ⟨i₁ + i₂, by rw [map_add, hi₁, hi₂]⟩
        simp only [Matrix.sub_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        refine hsum Finset.univ (fun k => (∑ r : Fin n, u.1 i r * (p r k - q r k)) * star (u.1 j k)) fun k _ => ?_
        have hinner : ∑ r : Fin n, u.1 i r * (p r k - q r k) ∈ Set.range φ :=
          hsum Finset.univ (fun r => u.1 i r * (p r k - q r k)) fun r _ => by
            obtain ⟨m, hm⟩ := hpq r k
            rw [← hm]; exact hφ.mul_left_mem (u.1 i r) m
        obtain ⟨l, hl⟩ := hinner
        rw [← hl]; exact hφ.mul_right_mem l _) =
    diffK0 hφ p q hp hq hpq := by
  let dHom : A →⋆ₐ[ℂ] DoubleAlg hφ :=
    { (diagHom hφ).toNonUnitalAlgHom with
      map_one' := rfl, commutes' := fun _ => rfl, map_star' := fun _ => rfl }
  let uD : unitary (Mat n (DoubleAlg hφ)) := unitaryMapMat dHom u
  dsimp only [diffK0]
  have hpq_u : ∀ i j : Fin n, (u.1 * p * star u.1) i j - (u.1 * q * star u.1) i j ∈ Set.range φ := fun i j => by
    have : u.1 * p * star u.1 - u.1 * q * star u.1 = u.1 * (p - q) * star u.1 := by noncomm_ring
    rw [show (u.1 * p * star u.1) i j - (u.1 * q * star u.1) i j =
        (u.1 * (p - q) * star u.1) i j from congrFun (congrFun this i) j]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → A),
        (∀ k ∈ s, f k ∈ Set.range φ) → ∑ k ∈ s, f k ∈ Set.range φ := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => exact ⟨0, by simp⟩
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        obtain ⟨i₁, hi₁⟩ := hf a (Finset.mem_cons_self a s)
        obtain ⟨i₂, hi₂⟩ := ih fun k hk => hf k (Finset.mem_cons_of_mem hk)
        exact ⟨i₁ + i₂, by rw [map_add, hi₁, hi₂]⟩
    refine hsum Finset.univ (fun k => (∑ r : Fin n, u.1 i r * (p r k - q r k)) * star (u.1 j k)) fun k _ => ?_
    obtain ⟨l, hl⟩ := hsum Finset.univ (fun r => u.1 i r * (p r k - q r k)) fun r _ => by
      obtain ⟨m, hm⟩ := hpq r k; rw [← hm]; exact hφ.mul_left_mem (u.1 i r) m
    rw [← hl]; exact hφ.mul_right_mem l _
  let P : Mat n (DoubleAlg hφ) := fun i j => ⟨(p i j, q i j), hpq i j⟩
  let Q : Mat n (DoubleAlg hφ) := fun i j => ⟨(q i j, q i j), ⟨0, by simp⟩⟩
  have hP : IsStarProjection P := isStarProjection_mat_double hφ P p q hp hq (fun _ _ => rfl) (fun _ _ => rfl)
  have hQ : IsStarProjection Q := isStarProjection_mat_double hφ Q q q hq hq (fun _ _ => rfl) (fun _ _ => rfl)
  have hdHom_apply : ∀ a : A, dHom a = ⟨(a, a), ⟨0, by simp⟩⟩ := fun _ => rfl
  have huD_apply : ∀ i j : Fin n, uD.1 i j = dHom (u.1 i j) := fun _ _ => rfl
  have hPeq : (fun i j => ⟨((u.1 * p * star u.1) i j, (u.1 * q * star u.1) i j), hpq_u i j⟩ :
      Mat n (DoubleAlg hφ)) = uD.1 * P * star uD.1 :=
    Matrix.ext fun i j => ext
      (by
        change (u.1 * p * star u.1) i j = ((uD.1 * P * star uD.1) i j).1.1
        rw [Matrix.mul_apply, Matrix.mul_apply, coe_sum, Prod.fst_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [coe_mul, Prod.fst_mul, Matrix.mul_apply, Matrix.mul_apply, coe_sum, Prod.fst_sum,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          coe_star, Prod.fst_star, huD_apply, hdHom_apply]
        exact congrArg (· * star (u.1 j k)) (Finset.sum_congr rfl fun r _ => by
          rw [coe_mul, Prod.fst_mul, huD_apply, hdHom_apply]))
      (by
        change (u.1 * q * star u.1) i j = ((uD.1 * P * star uD.1) i j).1.2
        rw [Matrix.mul_apply, Matrix.mul_apply, coe_sum, Prod.snd_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [coe_mul, Prod.snd_mul, Matrix.mul_apply, Matrix.mul_apply, coe_sum, Prod.snd_sum,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          coe_star, Prod.snd_star, huD_apply, hdHom_apply]
        exact congrArg (· * star (u.1 j k)) (Finset.sum_congr rfl fun r _ => by
          rw [coe_mul, Prod.snd_mul, huD_apply, hdHom_apply]))
  have hQeq : (fun i j => ⟨((u.1 * q * star u.1) i j, (u.1 * q * star u.1) i j), ⟨0, by simp⟩⟩ :
      Mat n (DoubleAlg hφ)) = uD.1 * Q * star uD.1 :=
    Matrix.ext fun i j => ext
      (by
        change (u.1 * q * star u.1) i j = ((uD.1 * Q * star uD.1) i j).1.1
        rw [Matrix.mul_apply, Matrix.mul_apply, coe_sum, Prod.fst_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [coe_mul, Prod.fst_mul, Matrix.mul_apply, Matrix.mul_apply, coe_sum, Prod.fst_sum,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          coe_star, Prod.fst_star, huD_apply, hdHom_apply]
        exact congrArg (· * star (u.1 j k)) (Finset.sum_congr rfl fun r _ => by
          rw [coe_mul, Prod.fst_mul, huD_apply, hdHom_apply]))
      (by
        change (u.1 * q * star u.1) i j = ((uD.1 * Q * star uD.1) i j).1.2
        rw [Matrix.mul_apply, Matrix.mul_apply, coe_sum, Prod.snd_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [coe_mul, Prod.snd_mul, Matrix.mul_apply, Matrix.mul_apply, coe_sum, Prod.snd_sum,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          coe_star, Prod.snd_star, huD_apply, hdHom_apply]
        exact congrArg (· * star (u.1 j k)) (Finset.sum_congr rfl fun r _ => by
          rw [coe_mul, Prod.snd_mul, huD_apply, hdHom_apply]))
  have h1 : K0Unital.classOf (uD.1 * P * star uD.1) (isStarProjection_conj_unitary hP uD) =
      K0Unital.classOf P hP :=
    (congrArg K0Unital.of (Quotient.sound (ProjZeroEq.of_mvNEq hP (isStarProjection_conj_unitary hP uD)
      (UnitaryEq.mvNEq hP ⟨uD, rfl⟩)))).symm
  have h2 : K0Unital.classOf (uD.1 * Q * star uD.1) (isStarProjection_conj_unitary hQ uD) =
      K0Unital.classOf Q hQ :=
    (congrArg K0Unital.of (Quotient.sound (ProjZeroEq.of_mvNEq hQ (isStarProjection_conj_unitary hQ uD)
      (UnitaryEq.mvNEq hQ ⟨uD, rfl⟩)))).symm
  exact congrArg (splitProj hφ) (congrArg (K0.equivK0Unital (DoubleAlg hφ)).symm
    (congrArg₂ Sub.sub
      ((k0ClassOf_congr (A := DoubleAlg hφ) hPeq).trans h1)
      ((k0ClassOf_congr (A := DoubleAlg hφ) hQeq).trans h2)))

lemma diffK0_diagSum (hφ : IdealEmbedding φ) {m n : ℕ}
    (p₁ q₁ : Mat m A) (hp₁ : IsStarProjection p₁) (hq₁ : IsStarProjection q₁)
    (hpq₁ : ∀ i j, p₁ i j - q₁ i j ∈ Set.range φ)
    (p₂ q₂ : Mat n A) (hp₂ : IsStarProjection p₂) (hq₂ : IsStarProjection q₂)
    (hpq₂ : ∀ i j, p₂ i j - q₂ i j ∈ Set.range φ) :
    diffK0 hφ (diagSum p₁ p₂) (diagSum q₁ q₂)
      (isStarProjection_diagSum hp₁ hp₂) (isStarProjection_diagSum hq₁ hq₂)
      (fun i j => by
        cases i using Fin.addCases with
        | left i => cases j using Fin.addCases with
          | left j => simpa [diagSum, rectDiagSum] using hpq₁ i j
          | right j => exact ⟨0, by simp [diagSum, rectDiagSum]⟩
        | right i => cases j using Fin.addCases with
          | left j => exact ⟨0, by simp [diagSum, rectDiagSum]⟩
          | right j => simpa [diagSum, rectDiagSum] using hpq₂ i j) =
    diffK0 hφ p₁ q₁ hp₁ hq₁ hpq₁ + diffK0 hφ p₂ q₂ hp₂ hq₂ hpq₂ := by
  dsimp only [diffK0]
  let P₁ : Mat m (DoubleAlg hφ) := fun i j => ⟨(p₁ i j, q₁ i j), hpq₁ i j⟩
  let Q₁ : Mat m (DoubleAlg hφ) := fun i j => ⟨(q₁ i j, q₁ i j), ⟨0, by simp⟩⟩
  let P₂ : Mat n (DoubleAlg hφ) := fun i j => ⟨(p₂ i j, q₂ i j), hpq₂ i j⟩
  let Q₂ : Mat n (DoubleAlg hφ) := fun i j => ⟨(q₂ i j, q₂ i j), ⟨0, by simp⟩⟩
  have hP₁ : IsStarProjection P₁ := isStarProjection_mat_double hφ P₁ p₁ q₁ hp₁ hq₁ (fun _ _ => rfl) (fun _ _ => rfl)
  have hQ₁ : IsStarProjection Q₁ := isStarProjection_mat_double hφ Q₁ q₁ q₁ hq₁ hq₁ (fun _ _ => rfl) (fun _ _ => rfl)
  have hP₂ : IsStarProjection P₂ := isStarProjection_mat_double hφ P₂ p₂ q₂ hp₂ hq₂ (fun _ _ => rfl) (fun _ _ => rfl)
  have hQ₂ : IsStarProjection Q₂ := isStarProjection_mat_double hφ Q₂ q₂ q₂ hq₂ hq₂ (fun _ _ => rfl) (fun _ _ => rfl)
  rw [← (splitProj hφ).map_add, ← (K0.equivK0Unital (DoubleAlg hφ)).symm.map_add]
  refine congrArg (splitProj hφ) (congrArg (K0.equivK0Unital (DoubleAlg hφ)).symm ?_)
  have hPpq : ∀ i j, diagSum p₁ p₂ i j - diagSum q₁ q₂ i j ∈ Set.range φ := fun i j => by
    cases i using Fin.addCases with
    | left i => cases j using Fin.addCases with
      | left j => simpa [diagSum, rectDiagSum] using hpq₁ i j
      | right j => exact ⟨0, by simp [diagSum, rectDiagSum]⟩
    | right i => cases j using Fin.addCases with
      | left j => exact ⟨0, by simp [diagSum, rectDiagSum]⟩
      | right j => simpa [diagSum, rectDiagSum] using hpq₂ i j
  let Pd : Mat (m + n) (DoubleAlg hφ) := fun i j => ⟨(diagSum p₁ p₂ i j, diagSum q₁ q₂ i j), hPpq i j⟩
  let Qd : Mat (m + n) (DoubleAlg hφ) := fun i j => ⟨(diagSum q₁ q₂ i j, diagSum q₁ q₂ i j), ⟨0, by simp⟩⟩
  have hPd : Pd = diagSum P₁ P₂ :=
    Matrix.ext fun i j => by
      cases i using Fin.addCases with
      | left i => cases j using Fin.addCases with
        | left j => exact Subtype.ext (Prod.ext
            (by simp only [Pd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]; rfl)
            (by simp only [Pd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]; rfl))
        | right j => exact Subtype.ext (Prod.ext
            (by simp only [Pd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂]; rfl)
            (by simp only [Pd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂]; rfl))
      | right i => cases j using Fin.addCases with
        | left j => exact Subtype.ext (Prod.ext
            (by simp only [Pd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁]; rfl)
            (by simp only [Pd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁]; rfl))
        | right j => exact Subtype.ext (Prod.ext
            (by simp only [Pd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]; rfl)
            (by simp only [Pd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]; rfl))
  have hQd : Qd = diagSum Q₁ Q₂ :=
    Matrix.ext fun i j => by
      cases i using Fin.addCases with
      | left i => cases j using Fin.addCases with
        | left j => exact Subtype.ext (Prod.ext
            (by simp only [Qd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]; rfl)
            (by simp only [Qd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]; rfl))
        | right j => exact Subtype.ext (Prod.ext
            (by simp only [Qd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂]; rfl)
            (by simp only [Qd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂]; rfl))
      | right i => cases j using Fin.addCases with
        | left j => exact Subtype.ext (Prod.ext
            (by simp only [Qd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁]; rfl)
            (by simp only [Qd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁]; rfl))
        | right j => exact Subtype.ext (Prod.ext
            (by simp only [Qd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]; rfl)
            (by simp only [Qd, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply,
              finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]; rfl))
  calc K0Unital.classOf Pd (isStarProjection_mat_double hφ Pd _ _ (isStarProjection_diagSum hp₁ hp₂) (isStarProjection_diagSum hq₁ hq₂) (fun _ _ => rfl) (fun _ _ => rfl)) -
        K0Unital.classOf Qd (isStarProjection_mat_double hφ Qd _ _ (isStarProjection_diagSum hq₁ hq₂) (isStarProjection_diagSum hq₁ hq₂) (fun _ _ => rfl) (fun _ _ => rfl))
      = K0Unital.classOf (diagSum P₁ P₂) (isStarProjection_diagSum hP₁ hP₂) -
          K0Unital.classOf (diagSum Q₁ Q₂) (isStarProjection_diagSum hQ₁ hQ₂) :=
        congrArg₂ Sub.sub (k0ClassOf_congr hPd) (k0ClassOf_congr hQd)
    _ = (K0Unital.classOf P₁ hP₁ + K0Unital.classOf P₂ hP₂) -
          (K0Unital.classOf Q₁ hQ₁ + K0Unital.classOf Q₂ hQ₂) :=
        congrArg₂ Sub.sub (K0Unital.classOf_diagSum P₁ hP₁ P₂ hP₂) (K0Unital.classOf_diagSum Q₁ hQ₁ Q₂ hQ₂)
    _ = (K0Unital.classOf P₁ hP₁ - K0Unital.classOf Q₁ hQ₁) +
          (K0Unital.classOf P₂ hP₂ - K0Unital.classOf Q₂ hQ₂) := by abel

lemma diffK0_naturality
    {I₁ A₁ I₂ A₂ : Type v}
    [NonUnitalCStarAlgebra I₁] [CStarAlgebra A₁]
    [NonUnitalCStarAlgebra I₂] [CStarAlgebra A₂]
    {φ₁ : I₁ →⋆ₙₐ[ℂ] A₁} {φ₂ : I₂ →⋆ₙₐ[ℂ] A₂}
    (hφ₁ : IdealEmbedding φ₁) (hφ₂ : IdealEmbedding φ₂)
    (α : I₁ →⋆ₙₐ[ℂ] I₂) (β : A₁ →⋆ₐ[ℂ] A₂)
    (hcomm : ∀ i : I₁, β (φ₁ i) = φ₂ (α i))
    {n : ℕ} (p q : Mat n A₁) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ∀ i j, p i j - q i j ∈ Set.range φ₁) :
    K0.map α (diffK0 hφ₁ p q hp hq hpq) =
      diffK0 hφ₂ (mapMat n β p) (mapMat n β q)
        (IsStarProjection.map hp _) (IsStarProjection.map hq _)
        (fun i j => by
          obtain ⟨k, hk⟩ := hpq i j
          exact ⟨α k, by rw [← hcomm k, hk, map_sub]; rfl⟩) := by
  let γ : DoubleAlg hφ₁ →⋆ₐ[ℂ] DoubleAlg hφ₂ :=
    { toFun := fun x => ⟨(β x.1.1, β x.1.2), by
        obtain ⟨k, hk⟩ := x.2
        exact ⟨α k, by rw [← hcomm k, hk, map_sub]⟩⟩
      map_one' := Subtype.ext (Prod.ext (map_one β) (map_one β))
      map_mul' := fun x y => Subtype.ext (Prod.ext (map_mul β _ _) (map_mul β _ _))
      map_zero' := Subtype.ext (Prod.ext (map_zero β) (map_zero β))
      map_add' := fun x y => Subtype.ext (Prod.ext (map_add β _ _) (map_add β _ _))
      commutes' := fun c => Subtype.ext (Prod.ext (AlgHomClass.commutes β c) (AlgHomClass.commutes β c))
      map_star' := fun x => Subtype.ext (Prod.ext (map_star β _) (map_star β _)) }
  have hsp : ∀ z : K0 (DoubleAlg hφ₁),
      K0.map α (splitProj hφ₁ z) = splitProj hφ₂ (K0.map γ.toNonUnitalStarAlgHom z) := fun z => by
    let x := splitProj hφ₁ z
    let y := K0.map (sndHom hφ₁) z
    have hz : z = K0.map (inlHom hφ₁) x + K0.map (diagHom hφ₁) y := eq_add_of_sub_eq (map_inl_splitProj hφ₁ z).symm
    have hcomp_eq : ∀ {X Y Z : Type v} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
        [NonUnitalCStarAlgebra Z] (g : Y →⋆ₙₐ[ℂ] Z) (f : X →⋆ₙₐ[ℂ] Y) (u : K0 X),
        K0.map g (K0.map f u) = K0.map (g.comp f) u :=
      fun g f u => (congrFun (congrArg DFunLike.coe (K0.map_comp g f)) u).symm
    have hγi : K0.map γ.toNonUnitalStarAlgHom (K0.map (inlHom hφ₁) x) = K0.map (inlHom hφ₂) (K0.map α x) :=
      (hcomp_eq γ.toNonUnitalStarAlgHom (inlHom hφ₁) x).trans
        ((congrFun (congrArg DFunLike.coe (congrArg K0.map
          (NonUnitalStarAlgHom.ext fun i => Subtype.ext (Prod.ext (hcomm i) (map_zero β)) :
            γ.toNonUnitalStarAlgHom.comp (inlHom hφ₁) = (inlHom hφ₂).comp α))) x).trans
          (hcomp_eq (inlHom hφ₂) α x).symm)
    have hγd : K0.map γ.toNonUnitalStarAlgHom (K0.map (diagHom hφ₁) y) =
        K0.map (diagHom hφ₂) (K0.map β.toNonUnitalStarAlgHom y) :=
      (hcomp_eq γ.toNonUnitalStarAlgHom (diagHom hφ₁) y).trans
        ((congrFun (congrArg DFunLike.coe (congrArg K0.map
          (NonUnitalStarAlgHom.ext fun _ => rfl :
            γ.toNonUnitalStarAlgHom.comp (diagHom hφ₁) = (diagHom hφ₂).comp β.toNonUnitalStarAlgHom))) y).trans
          (hcomp_eq (diagHom hφ₂) β.toNonUnitalStarAlgHom y).symm)
    calc K0.map α (splitProj hφ₁ z)
        = K0.map α x := rfl
      _ = splitProj hφ₂ (K0.map (inlHom hφ₂) (K0.map α x)) + 0 := by rw [splitProj_inl, add_zero]
      _ = splitProj hφ₂ (K0.map γ.toNonUnitalStarAlgHom (K0.map (inlHom hφ₁) x)) +
            splitProj hφ₂ (K0.map γ.toNonUnitalStarAlgHom (K0.map (diagHom hφ₁) y)) :=
          congrArg₂ (· + ·) (congrArg (splitProj hφ₂) hγi.symm)
            ((splitProj_diag hφ₂ (K0.map β.toNonUnitalStarAlgHom y)).symm.trans (congrArg (splitProj hφ₂) hγd.symm))
      _ = splitProj hφ₂ (K0.map γ.toNonUnitalStarAlgHom (K0.map (inlHom hφ₁) x) +
            K0.map γ.toNonUnitalStarAlgHom (K0.map (diagHom hφ₁) y)) :=
          ((splitProj hφ₂).map_add _ _).symm
      _ = splitProj hφ₂ (K0.map γ.toNonUnitalStarAlgHom z) := by
          rw [← (K0.map γ.toNonUnitalStarAlgHom).map_add, ← hz]
  dsimp only [diffK0]
  rw [hsp]
  refine congrArg (splitProj hφ₂) ?_
  apply (K0.equivK0Unital (DoubleAlg hφ₂)).injective
  let P₁ : Mat n (DoubleAlg hφ₁) := fun i j => ⟨(p i j, q i j), hpq i j⟩
  let Q₁ : Mat n (DoubleAlg hφ₁) := fun i j => ⟨(q i j, q i j), ⟨0, by simp⟩⟩
  have hP₁ : IsStarProjection P₁ := isStarProjection_mat_double hφ₁ P₁ p q hp hq (fun _ _ => rfl) (fun _ _ => rfl)
  have hQ₁ : IsStarProjection Q₁ := isStarProjection_mat_double hφ₁ Q₁ q q hq hq (fun _ _ => rfl) (fun _ _ => rfl)
  have h := K0.equivK0Unital_naturality γ
    ((K0.equivK0Unital (DoubleAlg hφ₁)).symm (K0Unital.classOf P₁ hP₁ - K0Unital.classOf Q₁ hQ₁))
  rw [AddEquiv.apply_symm_apply, (K0Unital.map γ).map_sub, K0Unital.map_classOf, K0Unital.map_classOf] at h
  rw [AddEquiv.apply_symm_apply]
  exact h

/-- For the unitization embedding `I → Unitization ℂ I`, the difference element `[p, s(p)]₀`
recovers `K0.classOfSubScalar p hp`. -/
lemma diffK0_unitization_eq {I : Type v} [NonUnitalCStarAlgebra I] {n : ℕ}
    (p : Mat n (Unitization ℂ I)) (hp : IsStarProjection p) :
    diffK0 (idealEmbedding_unitization I) p (mapMat n (unitizationScalarHom I) p)
      hp (IsStarProjection.map hp (mapMat n (unitizationScalarHom I)))
      (fun i j => ⟨(p i j).snd, by
        cases hpij : p i j using Unitization.ind with
        | inl_add_inr c a =>
          simp [hpij, unitizationScalarHom_apply]⟩) =
    K0.classOfSubScalar p hp := by
  let hI := idealEmbedding_unitization I
  let D := DoubleAlg hI
  let sI := unitizationScalarHom I
  let P : Mat n D := fun i j => ⟨(p i j, sI (p i j)), ⟨(p i j).snd, by
    cases hpij : p i j using Unitization.ind with
    | inl_add_inr c a =>
      simp [sI, unitizationScalarHom_apply]⟩⟩
  let Q : Mat n D := fun i j => ⟨(sI (p i j), sI (p i j)), ⟨0, by simp⟩⟩
  have hP : IsStarProjection P := isStarProjection_mat_double hI P p (mapMat n sI p) hp
    (IsStarProjection.map hp (mapMat n sI)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hQ : IsStarProjection Q := isStarProjection_mat_double hI Q (mapMat n sI p) (mapMat n sI p)
    (IsStarProjection.map hp (mapMat n sI)) (IsStarProjection.map hp (mapMat n sI)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hinj := K0.map_injective_of_splitExact (inlHom_injective hI) (exact_inl_snd hI) (snd_comp_diag hI)
  apply hinj
  dsimp only [diffK0]
  rw [map_inl_splitProj]
  have hsnd0 : ∀ (P' Q' : Mat n D) (hP' : IsStarProjection P') (hQ' : IsStarProjection Q'),
      (∀ i j, (P' i j).1.2 = (Q' i j).1.2) →
      K0.map (sndHom hI) ((K0.equivK0Unital D).symm (K0Unital.classOf P' hP' - K0Unital.classOf Q' hQ')) = 0 := by
    intro P' Q' hP' hQ' hsnd_eq
    apply (K0.equivK0Unital (Unitization ℂ I)).injective
    let sD : D →⋆ₐ[ℂ] Unitization ℂ I :=
      { (sndHom hI).toNonUnitalAlgHom with
        map_one' := rfl, commutes' := fun _ => rfl, map_star' := fun _ => rfl }
    have hnat := K0.equivK0Unital_naturality sD
      ((K0.equivK0Unital D).symm (K0Unital.classOf P' hP' - K0Unital.classOf Q' hQ'))
    rw [AddEquiv.apply_symm_apply, (K0Unital.map sD).map_sub, K0Unital.map_classOf,
      K0Unital.map_classOf] at hnat
    have hmat_eq : mapMat n sD P' = mapMat n sD Q' := Matrix.ext fun i j => hsnd_eq i j
    rw [k0ClassOf_congr (hq := IsStarProjection.map hQ' (mapMat n sD)) hmat_eq, sub_self] at hnat
    exact hnat.trans (K0.equivK0Unital (Unitization ℂ I)).map_zero.symm
  have h_elim : ∀ (z : K0 D), K0.map (sndHom hI) z = 0 →
      z - K0.map (diagHom hI) (K0.map (sndHom hI) z) = z := fun z hz => by
    rw [hz, (K0.map (diagHom hI)).map_zero, sub_zero]
  apply Eq.trans (h_elim _ ?_)
  swap
  · exact hsnd0 _ _ _ _ (fun _ _ => rfl)
  apply (K0.equivK0Unital D).injective
  rw [AddEquiv.apply_symm_apply]
  let α : Unitization ℂ I →⋆ₐ[ℂ] D :=
    { toFun := fun z => ⟨(z, sI z), ⟨z.snd, by
        cases z using Unitization.ind with
        | inl_add_inr c a => simp [sI, unitizationScalarHom_apply]⟩⟩
      map_one' := Subtype.ext (Prod.ext rfl (map_one sI))
      map_mul' := fun x y => Subtype.ext (Prod.ext rfl (map_mul sI x y))
      map_zero' := Subtype.ext (Prod.ext rfl (map_zero sI))
      map_add' := fun x y => Subtype.ext (Prod.ext rfl (map_add sI x y))
      commutes' := fun c => Subtype.ext (Prod.ext rfl (by
        rw [show (algebraMap ℂ D) c = c • (1 : D) from Algebra.algebraMap_eq_smul_one c,
          DoubleAlg.coe_smul, DoubleAlg.coe_one]
        change sI (algebraMap ℂ (Unitization ℂ I) c) = (c • (1 : Unitization ℂ I))
        rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]))
      map_star' := fun x => Subtype.ext (Prod.ext rfl (map_star sI x)) }
  have hcomp : (Unitization.starLift (NonUnitalStarAlgHom.id ℂ D)).comp (Unitization.starMap (inlHom hI)) = α := by
    apply StarAlgHom.ext; intro z
    cases z using Unitization.ind with
    | inl_add_inr c a =>
      simp only [StarAlgHom.comp_apply, map_add, Unitization.starMap_inr,
        ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes]
      have hinr : Unitization.starLift (NonUnitalStarAlgHom.id ℂ D) (Unitization.inr (inlHom hI a)) = inlHom hI a := by
        change Unitization.starLift.symm (Unitization.starLift (NonUnitalStarAlgHom.id ℂ D)) (inlHom hI a) = inlHom hI a
        rw [Equiv.symm_apply_apply]; rfl
      rw [hinr]
      apply Subtype.ext; refine Prod.ext ?_ ?_
      · rw [DoubleAlg.coe_add, DoubleAlg.coe_add]; rfl
      · rw [DoubleAlg.coe_add, DoubleAlg.coe_add]
        have h0 : sI (a : Unitization ℂ I) = 0 := by
          simp [sI, unitizationScalarHom_apply]
        exact congrArg (((algebraMap ℂ D c).1.2) + ·) h0.symm
  have hsplit_eq : K0.equivK0Unital D (K0.map (inlHom hI) (K0.classOfSubScalar p hp)) =
      K0Unital.map α (K0Unital.classOf p hp - K0Unital.classOf (mapMat n sI p) (IsStarProjection.map hp (mapMat n sI))) := by
    rw [K0.map_classOfSubScalar]
    change K0Unital.map (StarAlgHom.snd ℂ ℂ D)
      (K0Unital.map (K0.unitizationSplitEquiv D).toStarAlgHom
        (K0Unital.classOf (mapMat n (Unitization.starMap (inlHom hI)) p) _ -
         K0Unital.classOf (mapMat n (unitizationScalarHom D) (mapMat n (Unitization.starMap (inlHom hI)) p)) _)) = _
    rw [← AddMonoidHom.comp_apply, ← K0Unital.map_comp,
      show (StarAlgHom.snd ℂ ℂ D).comp (K0.unitizationSplitEquiv D).toStarAlgHom =
        Unitization.starLift (NonUnitalStarAlgHom.id ℂ D) from StarAlgHom.ext fun _ => rfl]
    rw [(K0Unital.map (Unitization.starLift (NonUnitalStarAlgHom.id ℂ D))).map_sub,
      (K0Unital.map α).map_sub,
      K0Unital.map_classOf, K0Unital.map_classOf,
      K0Unital.map_classOf, K0Unital.map_classOf]
    refine congrArg₂ Sub.sub (k0ClassOf_congr (A := D) (Matrix.ext fun i j => congrFun (congrArg DFunLike.coe hcomp) (p i j)))
      (k0ClassOf_congr (A := D) (Matrix.ext fun i j => ?_))
    have hsc : (unitizationScalarHom D) (Unitization.starMap (inlHom hI) (p i j)) =
        Unitization.starMap (inlHom hI) (sI (p i j)) :=
      congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap I (inlHom hI))) (p i j)
    change Unitization.starLift (NonUnitalStarAlgHom.id ℂ D)
        (unitizationScalarHom D (Unitization.starMap (inlHom hI) (p i j))) = α (sI (p i j))
    rw [hsc]; exact congrFun (congrArg DFunLike.coe hcomp) (sI (p i j))
  rw [hsplit_eq, (K0Unital.map α).map_sub, K0Unital.map_classOf, K0Unital.map_classOf]
  exact congrArg₂ Sub.sub rfl rfl

end DoubleAlg

end Double

/-! ### Action of `Mat n (Unitization ℂ B)` on `StdFinite n B` -/

section UnitizationMatAction

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Countable generation of `StdFinite n B` when `B` is σ-unital. -/
lemma countablyGenerated_stdFinite [IsSigmaUnital B] (n : ℕ) :
    CountablyGenerated B (StdFinite n B) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun _ => 0, fun x => by
      have : x = 0 := (WithCStarModule.equiv Bᵐᵒᵖ (Fin 0 → Bᵐᵒᵖ)).injective (funext fun i => i.elim0)
      rw [this]; exact subset_closure (Submodule.subset_span ⟨0, 0, by simp [rsmul_zero_right]⟩)⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨g, hg⟩ := IsSigmaUnital.out (B := B)
    have hbasis_rsmul : ∀ (i : Fin n) (x b : B),
        rsmul (stdFinBasis B n i x) b = stdFinBasis B n i (x * b) := fun i x b =>
      (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun k => by
        change MulOpposite.op b * stdFinBasis B n i x k = stdFinBasis B n i (x * b) k
        rw [stdFinBasis_apply, stdFinBasis_apply]
        by_cases hk : k = i <;> simp [hk, MulOpposite.op_mul])
    have hbasis_zero : ∀ i : Fin n, stdFinBasis B n i (0 : B) = 0 := fun i =>
      (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun k => by
        change stdFinBasis B n i (0 : B) k = 0; rw [stdFinBasis_apply]; simp)
    have hbasis_add : ∀ (i : Fin n) (x y : B),
        stdFinBasis B n i (x + y) = stdFinBasis B n i x + stdFinBasis B n i y := fun i x y =>
      (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun k => by
        change stdFinBasis B n i (x + y) k = stdFinBasis B n i x k + stdFinBasis B n i y k
        rw [stdFinBasis_apply, stdFinBasis_apply, stdFinBasis_apply]
        by_cases hk : k = i <;> simp [hk])
    have hbasis_sub : ∀ (i : Fin n) (x y : B),
        stdFinBasis B n i (x - y) = stdFinBasis B n i x - stdFinBasis B n i y := fun i x y =>
      (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun k => by
        change stdFinBasis B n i (x - y) k = stdFinBasis B n i x k - stdFinBasis B n i y k
        rw [stdFinBasis_apply, stdFinBasis_apply, stdFinBasis_apply]
        by_cases hk : k = i <;> simp [hk])
    have hbasis_smul : ∀ (i : Fin n) (c : ℂ) (x : B),
        stdFinBasis B n i (c • x) = c • stdFinBasis B n i x := fun i c x =>
      (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun k => by
        change stdFinBasis B n i (c • x) k = c • stdFinBasis B n i x k
        rw [stdFinBasis_apply, stdFinBasis_apply]
        by_cases hk : k = i <;> simp [hk])
    have hbasis_norm : ∀ (i : Fin n) (x : B), ‖stdFinBasis B n i x‖ = ‖x‖ := fun i x => by
      rw [norm_eq_sqrt_norm_innerR_self (B := B)]
      have hinner : innerR B (stdFinBasis B n i x) (stdFinBasis B n i x) = star x * x := by
        simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def, Finset.unop_sum,
          stdFinBasis_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hinner, CStarRing.norm_star_mul_self, Real.sqrt_mul_self (norm_nonneg x)]
    let gen : ℕ → StdFinite n B := fun k =>
      stdFinBasis B n ⟨k % n, Nat.mod_lt k hpos⟩ (g (k / n))
    refine ⟨gen, ?_⟩
    intro v
    let S := Submodule.span ℂ { y : StdFinite n B | ∃ (k : ℕ) (b : B), y = rsmul (gen k) b }
    rw [Metric.mem_closure_iff]
    intro ε hε
    let vc : Fin n → B := fun i => (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ) v i).unop
    have hcoord : ∀ i : Fin n, ∃ s ∈ Submodule.span ℂ { y : B | ∃ (m : ℕ) (b : B), y = g m * b },
        ‖vc i - s‖ < ε / (n : ℝ) := fun i => by
      obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.mp (hg (vc i)) (ε / (n : ℝ)) (by positivity)
      exact ⟨s, hs, by simpa [dist_eq_norm] using hd⟩
    choose s hs hsd using hcoord
    have hlift : ∀ i : Fin n, stdFinBasis B n i (s i) ∈ S := fun i => by
      refine Submodule.span_induction (p := fun y _ => stdFinBasis B n i y ∈ S) ?_ ?_ ?_ ?_ (hs i)
      · rintro _ ⟨m, b, rfl⟩
        have hidx : (m * n + i.val) % n = i.val := by
          simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt i.isLt]
        have hdiv : (m * n + i.val) / n = m := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt i.isLt, add_zero]
        refine Submodule.subset_span ⟨m * n + i.val, b, ?_⟩
        dsimp [gen]
        rw [show (⟨(m * n + i.val) % n, _⟩ : Fin n) = i from Fin.ext hidx, hdiv, hbasis_rsmul]
      · rw [hbasis_zero]; exact S.zero_mem
      · rintro x y _ _ hx hy; rw [hbasis_add]; exact S.add_mem hx hy
      · rintro c x _ hx; rw [hbasis_smul]; exact S.smul_mem c hx
    refine ⟨∑ i : Fin n, stdFinBasis B n i (s i), S.sum_mem fun i _ => hlift i, ?_⟩
    rw [dist_eq_norm]
    have hv_eq : v = ∑ i : Fin n, stdFinBasis B n i (vc i) :=
      (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun j => by
        have : (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ) (∑ i : Fin n, stdFinBasis B n i (vc i))) j =
            ∑ i : Fin n, stdFinBasis B n i (vc i) j := by
          have hs : ∀ s : Finset (Fin n),
              WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ) (∑ i ∈ s, stdFinBasis B n i (vc i)) j =
              ∑ i ∈ s, stdFinBasis B n i (vc i) j := fun s => by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons, ← ih]
              rfl
          exact hs Finset.univ
        rw [this, Finset.sum_eq_single j]
        · rw [stdFinBasis_apply]; simp [vc]
        · intro i _ hi; rw [stdFinBasis_apply]; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ j) h)
    rw [hv_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin n, (stdFinBasis B n i (vc i) - stdFinBasis B n i (s i))‖
        ≤ ∑ i : Fin n, ‖stdFinBasis B n i (vc i - s i)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [hbasis_sub]
      _ = ∑ i : Fin n, ‖vc i - s i‖ :=
          Finset.sum_congr rfl fun i _ => hbasis_norm i _
      _ < ∑ _i : Fin n, ε / (n : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) fun i _ => hsd i
      _ = ε := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- Unital `*-`action of `Mat n (Unitization ℂ B)` on `StdFinite n B`. -/
def unitizationMatAction (n : ℕ) :
    Mat n (Unitization ℂ B) →⋆ₐ[ℂ] Adjointable B (StdFinite n B) (StdFinite n B) where
  toFun M :=
    { toFun := fun v => (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun i =>
        MulOpposite.op (∑ j : Fin n, ((M i j).fst • (v j).unop + (M i j).snd * (v j).unop))
      adjointFun := fun v => (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun i =>
        MulOpposite.op (∑ j : Fin n, ((star (M j i)).fst • (v j).unop + (star (M j i)).snd * (v j).unop))
      inner_map_left := fun v w => by
        simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.equiv_symm_pi_apply,
          WithCStarModule.inner_def, Finset.unop_sum, MulOpposite.unop_mul,
          MulOpposite.unop_star, MulOpposite.unop_op]
        simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [star_add, star_smul, star_mul, Unitization.fst_star, Unitization.snd_star,
          add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc] }
  map_one' := Adjointable.ext fun v =>
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun i => by
      apply MulOpposite.unop_injective
      change ∑ j : Fin n, (((1 : Mat n (Unitization ℂ B)) i j).fst • (v j).unop +
          ((1 : Mat n (Unitization ℂ B)) i j).snd * (v j).unop) = (v i).unop
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h)
  map_mul' M N := Adjointable.ext fun v =>
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun i => by
      apply MulOpposite.unop_injective
      change ∑ k : Fin n, ((∑ j : Fin n, M i j * N j k).fst • (v k).unop +
          (∑ j : Fin n, M i j * N j k).snd * (v k).unop) =
        ∑ j : Fin n, ((M i j).fst • (∑ k : Fin n, ((N j k).fst • (v k).unop + (N j k).snd * (v k).unop)) +
          (M i j).snd * (∑ k : Fin n, ((N j k).fst • (v k).unop + (N j k).snd * (v k).unop)))
      simp only [Finset.smul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfst : (∑ j : Fin n, M i j * N j k).fst = ∑ j : Fin n, (M i j).fst * (N j k).fst := by
        change unitizationProjHom B (∑ j, M i j * N j k) = _; simp [map_sum, map_mul]
      have hsnd : (∑ j : Fin n, M i j * N j k).snd =
          ∑ j : Fin n, ((M i j).fst • (N j k).snd + (N j k).fst • (M i j).snd + (M i j).snd * (N j k).snd) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, Unitization.snd_add, ih, Unitization.snd_mul]
      rw [hfst, hsnd, Finset.sum_smul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      abel)
  map_zero' := Adjointable.ext fun v =>
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun i => by
      apply MulOpposite.unop_injective
      change ∑ j : Fin n, (((0 : Mat n (Unitization ℂ B)) i j).fst • (v j).unop +
          ((0 : Mat n (Unitization ℂ B)) i j).snd * (v j).unop) = 0
      simp [Matrix.zero_apply])
  map_add' M N := Adjointable.ext fun v =>
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun i => by
      apply MulOpposite.unop_injective
      change ∑ j : Fin n, (((M + N) i j).fst • (v j).unop + ((M + N) i j).snd * (v j).unop) =
        (∑ j : Fin n, ((M i j).fst • (v j).unop + (M i j).snd * (v j).unop)) +
        (∑ j : Fin n, ((N i j).fst • (v j).unop + (N i j).snd * (v j).unop))
      simp only [Matrix.add_apply, Unitization.fst_add, Unitization.snd_add, add_smul, add_mul,
        Finset.sum_add_distrib]
      abel)
  commutes' c := Adjointable.ext fun v =>
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun i => by
      apply MulOpposite.unop_injective
      change ∑ j : Fin n, ((algebraMap ℂ (Mat n (Unitization ℂ B)) c i j).fst • (v j).unop +
          (algebraMap ℂ (Mat n (Unitization ℂ B)) c i j).snd * (v j).unop) = c • (v i).unop
      rw [Finset.sum_eq_single i]
      · simp [Matrix.algebraMap_eq_diagonal, Unitization.algebraMap_eq_inl]
      · intro j _ hj; simp [Matrix.algebraMap_eq_diagonal, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h)
  map_star' M := Adjointable.ext fun v => rfl

/-- The action of `M - s(M)` lies in `𝒦(StdFinite n B)`. -/
lemma unitizationMatAction_sub_scalar_mem_compact (n : ℕ) (M : Mat n (Unitization ℂ B)) :
    unitizationMatAction n (M - mapMat n (unitizationScalarHom B) M) ∈
      compactClosedStarIdeal B (StdFinite n B) := by
  have heq : unitizationMatAction n (M - mapMat n (unitizationScalarHom B) M) =
      cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix fun i j => (M i j).snd) :=
    Adjointable.ext fun v =>
      (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun i => by
        apply MulOpposite.unop_injective
        change ∑ j : Fin n, (((M i j - unitizationScalarHom B (M i j)).fst • (v j).unop) +
            ((M i j - unitizationScalarHom B (M i j)).snd * (v j).unop)) =
          ∑ j : Fin n, (M i j).snd * (v j).unop
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [unitizationScalarHom_apply])
  rw [heq]; exact cstarMatrixToAdjointable_mem_compact B n _

end UnitizationMatAction

/-! ### The homomorphism `K0.toKK : K0 B →+ KK ℂ B` -/

set_option synthInstance.maxSize 512

section K0ToKK

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [IsSigmaUnital B]

/-- The Kasparov `(ℂ, B)`-bimodule `(B^n ⊕ B^n, diag(1, -1), diag(P, s(P)), swap)` associated
to a projection `p : Mat n (Unitization ℂ B)`. -/
noncomputable def fredholmPair {n : ℕ} (p : Mat n (Unitization ℂ B)) (hp : IsStarProjection p) :
    KasparovBimodule ℂ B where
  carrier := DirectSumMod B (StdFinite n B) (StdFinite n B)
  countablyGenerated :=
    countablyGenerated_directSum B (StdFinite n B)
      (countablyGenerated_stdFinite n) (countablyGenerated_stdFinite n)
  grading := diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))
  grading_adj := by rw [diagOp_adj]; exact Adjointable.ext fun _ => rfl
  grading_sq := by
    rw [diagOp_comp,
      show (Adjointable.id B (StdFinite n B)).comp (Adjointable.id B (StdFinite n B)) =
        Adjointable.id B (StdFinite n B) from Adjointable.ext fun _ => rfl,
      show (-Adjointable.id B (StdFinite n B)).comp (-Adjointable.id B (StdFinite n B)) =
        Adjointable.id B (StdFinite n B) from Adjointable.ext fun x => by simp, diagOp_id]
  leftAct :=
    { toFun := fun c => c • diagOp (unitizationMatAction (B := B) n p)
        (unitizationMatAction (B := B) n (mapMat n (unitizationScalarHom B) p))
      map_smul' := fun c d => by simp [smul_smul]
      map_zero' := by simp
      map_add' := fun c d => by simp [add_smul]
      map_mul' := fun c d => by
        have hP : IsStarProjection (unitizationMatAction n p) := IsStarProjection.map hp _
        have hQ : IsStarProjection (unitizationMatAction n (mapMat n (unitizationScalarHom B) p)) :=
          IsStarProjection.map (IsStarProjection.map hp _) _
        change (c * d) • diagOp (unitizationMatAction (B := B) n p)
            (unitizationMatAction (B := B) n (mapMat n (unitizationScalarHom B) p)) =
          (c • diagOp (unitizationMatAction (B := B) n p)
            (unitizationMatAction (B := B) n (mapMat n (unitizationScalarHom B) p))).comp
          (d • diagOp (unitizationMatAction (B := B) n p)
            (unitizationMatAction (B := B) n (mapMat n (unitizationScalarHom B) p)))
        rw [adj_smul_comp, adj_comp_smul, smul_smul, diagOp_comp,
          show (unitizationMatAction n p).comp (unitizationMatAction n p) = unitizationMatAction n p from
            hP.isIdempotentElem.eq,
          show (unitizationMatAction n (mapMat n (unitizationScalarHom B) p)).comp
              (unitizationMatAction n (mapMat n (unitizationScalarHom B) p)) =
              unitizationMatAction n (mapMat n (unitizationScalarHom B) p) from
            hQ.isIdempotentElem.eq]
      map_star' := fun c => by
        have hP : IsStarProjection (unitizationMatAction n p) := IsStarProjection.map hp _
        have hQ : IsStarProjection (unitizationMatAction n (mapMat n (unitizationScalarHom B) p)) :=
          IsStarProjection.map (IsStarProjection.map hp _) _
        change star c • diagOp (unitizationMatAction (B := B) n p)
            (unitizationMatAction (B := B) n (mapMat n (unitizationScalarHom B) p)) =
          (c • diagOp (unitizationMatAction (B := B) n p)
            (unitizationMatAction (B := B) n (mapMat n (unitizationScalarHom B) p))).adj
        rw [Adjointable.adj_smul, diagOp_adj,
          show (unitizationMatAction n p).adj = unitizationMatAction n p from hP.isSelfAdjoint.star_eq,
          show (unitizationMatAction n (mapMat n (unitizationScalarHom B) p)).adj =
              unitizationMatAction n (mapMat n (unitizationScalarHom B) p) from hQ.isSelfAdjoint.star_eq] }
  leftAct_even c := Adjointable.ext fun x =>
    (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
      (by
        simp [diagOp, blockOp])
      (by
        simp [diagOp, blockOp]))
  op := swapOp (B := B) (E := StdFinite n B)
  op_odd := Adjointable.ext fun x =>
    (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
      (by simp [swapOp, diagOp, blockOp])
      (by simp [swapOp, diagOp, blockOp]))
  selfAdj_compact c := by
    rw [show (swapOp (B := B) (E := StdFinite n B)).adj = swapOp from swapOp_adj, sub_self]
    change (c • diagOp (unitizationMatAction n p) (unitizationMatAction n (mapMat n (unitizationScalarHom B) p))).comp 0 ∈ _
    rw [show (c • diagOp (unitizationMatAction n p) (unitizationMatAction n (mapMat n (unitizationScalarHom B) p))).comp 0 = 0 from
      Adjointable.ext fun _ => by simp]
    exact (compactClosedStarIdeal _ _).zero_mem
  sq_sub_one_compact c := by
    rw [swapOp_comp_self, sub_self]
    change (c • diagOp (unitizationMatAction n p) (unitizationMatAction n (mapMat n (unitizationScalarHom B) p))).comp 0 ∈ _
    rw [show (c • diagOp (unitizationMatAction n p) (unitizationMatAction n (mapMat n (unitizationScalarHom B) p))).comp 0 = 0 from
      Adjointable.ext fun _ => by simp]
    exact (compactClosedStarIdeal _ _).zero_mem
  comm_compact c := by
    let P := unitizationMatAction n p
    let Q := unitizationMatAction n (mapMat n (unitizationScalarHom B) p)
    let K := P - Q
    have hK : K ∈ compactClosedStarIdeal B (StdFinite n B) := by
      have : K = unitizationMatAction n (p - mapMat n (unitizationScalarHom B) p) := (map_sub _ _ _).symm
      rw [this]; exact unitizationMatAction_sub_scalar_mem_compact n p
    let iL := inlOp B (StdFinite n B) (StdFinite n B)
    have heq : swapOp.comp (c • diagOp P Q) - (c • diagOp P Q).comp swapOp =
        c • (-((iL.comp K).comp iL.adj).comp swapOp +
             swapOp.comp ((iL.comp K).comp iL.adj)) :=
      Adjointable.ext fun x =>
        (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
          (by simp [swapOp, diagOp, blockOp, iL, inlOp, K, smul_sub])
          (by simp [swapOp, diagOp, blockOp, iL, inlOp, K, smul_sub]))
    change swapOp.comp (c • diagOp P Q) - (c • diagOp P Q).comp swapOp ∈ _
    rw [heq]
    have hmid : ((inlOp B (StdFinite n B) (StdFinite n B)).comp K).comp (inlOp B (StdFinite n B) (StdFinite n B)).adj ∈
        compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B)) :=
      comp_compact_comp_mem (inlOp B (StdFinite n B) (StdFinite n B)) hK (inlOp B (StdFinite n B) (StdFinite n B)).adj
    exact (compactClosedStarIdeal _ _).smul_mem c
      ((compactClosedStarIdeal _ _).add_mem
        ((compactClosedStarIdeal _ _).neg_mem ((compactClosedStarIdeal _ _).mul_mem_right hmid _))
        ((compactClosedStarIdeal _ _).mul_mem_left _ hmid))

lemma fredholmPair_scalar_isDegenerate {n : ℕ} (p : Mat n (Unitization ℂ B))
    (hp : IsStarProjection p) :
    (fredholmPair (mapMat n (unitizationScalarHom B) p) (IsStarProjection.map hp _)).IsDegenerate :=
  fun c =>
    have hidem : mapMat n (unitizationScalarHom B) (mapMat n (unitizationScalarHom B) p) =
        mapMat n (unitizationScalarHom B) p := Matrix.ext fun i j => by simp [mapMat_apply]
    ⟨by change (c • diagOp (unitizationMatAction n (mapMat n (unitizationScalarHom B) p))
            (unitizationMatAction n (mapMat n (unitizationScalarHom B) (mapMat n (unitizationScalarHom B) p)))).comp
          ((swapOp (B := B) (E := StdFinite n B)) - (swapOp (B := B) (E := StdFinite n B)).adj) = 0
        rw [swapOp_adj, sub_self]; exact Adjointable.ext fun _ => by simp,
     by change (c • diagOp (unitizationMatAction n (mapMat n (unitizationScalarHom B) p))
            (unitizationMatAction n (mapMat n (unitizationScalarHom B) (mapMat n (unitizationScalarHom B) p)))).comp
          ((swapOp (B := B) (E := StdFinite n B)).comp (swapOp (B := B) (E := StdFinite n B)) -
            Adjointable.id B (DirectSumMod B (StdFinite n B) (StdFinite n B))) = 0
        rw [swapOp_comp_self, sub_self]; exact Adjointable.ext fun _ => by simp,
     by change (swapOp (B := B) (E := StdFinite n B)).comp
            (c • diagOp (unitizationMatAction n (mapMat n (unitizationScalarHom B) p))
              (unitizationMatAction n (mapMat n (unitizationScalarHom B) (mapMat n (unitizationScalarHom B) p)))) -
          (c • diagOp (unitizationMatAction n (mapMat n (unitizationScalarHom B) p))
              (unitizationMatAction n (mapMat n (unitizationScalarHom B) (mapMat n (unitizationScalarHom B) p)))).comp
            (swapOp (B := B) (E := StdFinite n B)) = 0
        rw [hidem]
        exact Adjointable.ext fun x =>
          (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
            (by simp [swapOp, diagOp, blockOp])
            (by simp [swapOp, diagOp, blockOp]))⟩

private lemma conj_unitary_comm_compact (n : ℕ) (q' : Mat n (Unitization ℂ B))
    (F' : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)))
    (hF'_sub : F' - swapOp ∈
      compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B)))
    (c : ℂ) :
    F'.comp (c • diagOp (unitizationMatAction n q')
        (unitizationMatAction n (mapMat n (unitizationScalarHom B) q'))) -
      (c • diagOp (unitizationMatAction n q')
        (unitizationMatAction n (mapMat n (unitizationScalarHom B) q'))).comp F' ∈
      compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B)) := by
  let P' := unitizationMatAction n q'
  let Q' := unitizationMatAction n (mapMat n (unitizationScalarHom B) q')
  let I_ds := compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B))
  let sw : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)) :=
    swapOp (B := B) (E := StdFinite n B)
  let Ac : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)) := c • diagOp P' Q'
  have hdecomp_c : F'.comp Ac - Ac.comp F' =
      (F' - sw).comp Ac - Ac.comp (F' - sw) + (sw.comp Ac - Ac.comp sw) :=
    Adjointable.ext fun x => by
      change F' (Ac x) - Ac (F' x) =
        ((F' (Ac x) - sw (Ac x)) - Ac (F' x - sw x)) + (sw (Ac x) - Ac (sw x))
      rw [Ac.map_sub]; abel
  have hPQ : P' - Q' ∈ compactClosedStarIdeal B (StdFinite n B) := by
    rw [show P' - Q' = unitizationMatAction n (q' - mapMat n (unitizationScalarHom B) q') from
      (map_sub _ _ _).symm]
    exact unitizationMatAction_sub_scalar_mem_compact n q'
  let iL' := inlOp B (StdFinite n B) (StdFinite n B)
  let hmid : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)) :=
    (iL'.comp (P' - Q')).comp iL'.adj
  have hmid_K : hmid ∈ I_ds := comp_compact_comp_mem iL' hPQ iL'.adj
  have hcomm_c : sw.comp Ac - Ac.comp sw ∈ I_ds := by
    have hEq : sw.comp Ac - Ac.comp sw = c • (-(hmid.comp sw) + sw.comp hmid) :=
      Adjointable.ext fun x => by
        change sw (c • diagOp P' Q' x) - c • diagOp P' Q' (sw x) =
          c • (-(hmid (sw x)) + sw (hmid x))
        rw [sw.map_smul, ← smul_sub]
        refine congrArg (c • ·)
          (directSum_ext (B := B) (E₁ := StdFinite n B) (E₂ := StdFinite n B) ?_ ?_)
        · simp only [sw, hmid, iL', swapOp, diagOp, blockOp, inlOp,
            Adjointable.sub_apply, Adjointable.neg_apply,
            Adjointable.comp_apply, Adjointable.zero_apply, Adjointable.adj_apply,
            add_zero, zero_add, Equiv.apply_symm_apply]
          change Q' (WithCStarModule.equiv Bᵐᵒᵖ _ x).2 - P' (WithCStarModule.equiv Bᵐᵒᵖ _ x).2 =
            -(P' (WithCStarModule.equiv Bᵐᵒᵖ _ x).2 - Q' (WithCStarModule.equiv Bᵐᵒᵖ _ x).2) + 0
          abel
        · simp only [sw, hmid, iL', swapOp, diagOp, blockOp, inlOp,
            Adjointable.sub_apply, Adjointable.neg_apply,
            Adjointable.comp_apply, Adjointable.zero_apply, Adjointable.adj_apply,
            add_zero, zero_add, Equiv.apply_symm_apply]
          change P' (WithCStarModule.equiv Bᵐᵒᵖ _ x).1 - Q' (WithCStarModule.equiv Bᵐᵒᵖ _ x).1 =
            -0 + (P' (WithCStarModule.equiv Bᵐᵒᵖ _ x).1 - Q' (WithCStarModule.equiv Bᵐᵒᵖ _ x).1)
          abel
    rw [hEq]
    exact I_ds.smul_mem c (I_ds.add_mem (I_ds.neg_mem (I_ds.mul_mem_right hmid_K _))
      (I_ds.mul_mem_left _ hmid_K))
  change F'.comp Ac - Ac.comp F' ∈ I_ds
  rw [hdecomp_c]
  exact I_ds.add_mem (I_ds.sub_mem (I_ds.mul_mem_right hF'_sub Ac)
    (I_ds.mul_mem_left Ac hF'_sub)) hcomm_c

private lemma conj_unitary_sub_swap_compact {n : ℕ}
    (U1 U2 : Adjointable B (StdFinite n B) (StdFinite n B))
    (F' : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)))
    (hK : U1.comp U2.adj - Adjointable.id B (StdFinite n B) ∈
      compactClosedStarIdeal B (StdFinite n B))
    (hF'_app : ∀ x, F' x = (WithCStarModule.equiv Bᵐᵒᵖ _).symm (U1 (U2.adj x.snd), U2 (U1.adj x.fst))) :
    F' - swapOp ∈
      compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B)) := by
  have hK' : U2.comp U1.adj - Adjointable.id B (StdFinite n B) ∈
      compactClosedStarIdeal B (StdFinite n B) := by
    have := (compactClosedStarIdeal B (StdFinite n B)).star_mem _ hK
    change (U1.comp U2.adj - Adjointable.id B (StdFinite n B)).adj ∈ _ at this
    rw [Adjointable.adj_sub, Adjointable.adj_comp, Adjointable.adj_adj, Adjointable.adj_id] at this
    exact this
  let iL := inlOp B (StdFinite n B) (StdFinite n B)
  let iR := inrOp B (StdFinite n B) (StdFinite n B)
  let M1 : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)) :=
    (iL.comp (U1.comp U2.adj - Adjointable.id B (StdFinite n B))).comp iL.adj
  let M2 : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)) :=
    (iR.comp (U2.comp U1.adj - Adjointable.id B (StdFinite n B))).comp iR.adj
  have hdecomp : F' - swapOp = M1.comp swapOp + M2.comp swapOp :=
    Adjointable.ext fun x =>
      (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
        (by
          rw [Adjointable.sub_apply, Adjointable.add_apply, hF'_app]
          simp [M1, M2, iL, iR, inlOp, inrOp, swapOp, Adjointable.comp_apply, Adjointable.adj_apply])
        (by
          rw [Adjointable.sub_apply, Adjointable.add_apply, hF'_app]
          simp [M1, M2, iL, iR, inlOp, inrOp, swapOp, Adjointable.comp_apply, Adjointable.adj_apply]))
  rw [hdecomp]
  exact (compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B))).add_mem
    ((compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B))).mul_mem_right (comp_compact_comp_mem iL hK iL.adj) _)
    ((compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B))).mul_mem_right (comp_compact_comp_mem iR hK' iR.adj) _)

private lemma conj_unitary_op_odd {n : ℕ}
    (U1 U2 : Adjointable B (StdFinite n B) (StdFinite n B))
    (F' : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)))
    (hF'_app : ∀ x, F' x = (WithCStarModule.equiv Bᵐᵒᵖ _).symm (U1 (U2.adj x.snd), U2 (U1.adj x.fst))) :
    F'.comp (diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))) =
      -(diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))).comp F' :=
  Adjointable.ext fun x => directSum_ext (B := B) (E₁ := StdFinite n B) (E₂ := StdFinite n B)
    (by
      change (F' (diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B)) x)).1 =
        -((diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B)) (F' x)).1)
      rw [hF'_app, hF'_app]
      simp only [diagOp_fst_val, diagOp_snd_val, Adjointable.id_apply, Adjointable.neg_apply,
        directSum_symm_fst, U2.adj.map_neg, U1.map_neg])
    (by
      change (F' (diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B)) x)).2 =
        -((diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B)) (F' x)).2)
      rw [hF'_app, hF'_app]
      simp only [diagOp_fst_val, diagOp_snd_val, Adjointable.id_apply, Adjointable.neg_apply,
        directSum_symm_fst, directSum_symm_snd, neg_neg])

private lemma conj_unitary_grading_comm {n : ℕ}
    (U1 U2 : Adjointable B (StdFinite n B) (StdFinite n B))
    (U : AdjointableEquiv B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)))
    (hU_def : U.toAdjointable = diagOp U1 U2) :
    U.toAdjointable.comp (diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))) =
      (diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))).comp U.toAdjointable :=
  Adjointable.ext fun x => directSum_ext (B := B) (E₁ := StdFinite n B) (E₂ := StdFinite n B)
    (by
      change (U.toAdjointable (diagOp (Adjointable.id _ _) (-Adjointable.id _ _) x)).1 =
        (diagOp (Adjointable.id _ _) (-Adjointable.id _ _) (U.toAdjointable x)).1
      rw [hU_def]; simp only [diagOp_fst_val, Adjointable.id_apply])
    (by
      change (U.toAdjointable (diagOp (Adjointable.id _ _) (-Adjointable.id _ _) x)).2 =
        (diagOp (Adjointable.id _ _) (-Adjointable.id _ _) (U.toAdjointable x)).2
      rw [hU_def]; simp only [diagOp_snd_val, Adjointable.id_apply, Adjointable.neg_apply, U2.map_neg])

private lemma conj_unitary_leftAct_comm {n : ℕ}
    (p : Mat n (Unitization ℂ B)) (u : unitary (Mat n (Unitization ℂ B)))
    (U1 U2 : Adjointable B (StdFinite n B) (StdFinite n B))
    (hU1_def : U1 = unitizationMatAction n u.1)
    (hU2_def : U2 = unitizationMatAction n (unitaryMapMat (unitizationScalarHom B) u).1)
    (U : AdjointableEquiv B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)))
    (hU_def : U.toAdjointable = diagOp U1 U2) (c : ℂ) :
    let sB := unitizationScalarHom B
    U.toAdjointable.comp (c • diagOp (unitizationMatAction n p) (unitizationMatAction n (mapMat n sB p))) =
      (c • diagOp (unitizationMatAction n (u.1 * p * star u.1))
        (unitizationMatAction n (mapMat n sB (u.1 * p * star u.1)))).comp U.toAdjointable := by
  intro sB
  let uS : unitary (Mat n (Unitization ℂ B)) := unitaryMapMat sB u
  have hmul0 : u.1 * p = (u.1 * p * star u.1) * u.1 := by
    rw [mul_assoc, mul_assoc, (Unitary.mem_iff.mp u.2).1, mul_one]
  let P1 := unitizationMatAction n p
  let P2 := unitizationMatAction n (mapMat n sB p)
  let Q1 := unitizationMatAction n (u.1 * p * star u.1)
  let Q2 := unitizationMatAction n (mapMat n sB (u.1 * p * star u.1))
  have hfst_smul : ∀ (y : DirectSumMod B (StdFinite n B) (StdFinite n B)),
      (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (c • y)).1 =
        c • (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) y).1 := fun _ => rfl
  have hsnd_smul : ∀ (y : DirectSumMod B (StdFinite n B) (StdFinite n B)),
      (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (c • y)).2 =
        c • (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) y).2 := fun _ => rfl
  refine Adjointable.ext fun x =>
    (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext ?_ ?_)
  · change (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (U.toAdjointable (c • diagOp P1 P2 x))).1 =
      (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (c • diagOp Q1 Q2 (U.toAdjointable x))).1
    rw [hU_def, diagOp_fst, hfst_smul, hfst_smul, U1.map_smul, diagOp_fst, diagOp_fst, diagOp_fst, hU1_def]
    refine congrArg (c • ·) ?_
    have hact : unitizationMatAction n u.1 * P1 = Q1 * unitizationMatAction n u.1 := by
      change unitizationMatAction n u.1 * unitizationMatAction n p =
        unitizationMatAction n (u.1 * p * star u.1) * unitizationMatAction n u.1
      exact (map_mul (unitizationMatAction n) u.1 p).symm.trans
        ((congrArg (unitizationMatAction n) hmul0).trans
          (map_mul (unitizationMatAction n) (u.1 * p * star u.1) u.1))
    exact congrArg (fun T : Adjointable B (StdFinite n B) (StdFinite n B) =>
      T (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) x).1) hact
  · change (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (U.toAdjointable (c • diagOp P1 P2 x))).2 =
      (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (c • diagOp Q1 Q2 (U.toAdjointable x))).2
    rw [hU_def, diagOp_snd, hsnd_smul, hsnd_smul, U2.map_smul, diagOp_snd, diagOp_snd, diagOp_snd, hU2_def]
    refine congrArg (c • ·) ?_
    have hmul : mapMat n sB u.1 * mapMat n sB p = mapMat n sB (u.1 * p * star u.1) * mapMat n sB u.1 := by
      simpa only [map_mul] using congrArg (mapMat n sB) hmul0
    have hact : unitizationMatAction n (mapMat n sB u.1) * P2 = Q2 * unitizationMatAction n (mapMat n sB u.1) := by
      change unitizationMatAction n (mapMat n sB u.1) * unitizationMatAction n (mapMat n sB p) =
        unitizationMatAction n (mapMat n sB (u.1 * p * star u.1)) * unitizationMatAction n (mapMat n sB u.1)
      rw [← map_mul, hmul, map_mul]
    exact congrArg (fun T : Adjointable B (StdFinite n B) (StdFinite n B) =>
      T (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) x).2) hact

private lemma kk_mk_eq_of_unitary_and_compact (E E' : KasparovBimodule ℂ B)
    (F' : Adjointable B E'.carrier E'.carrier)
    (hF'_odd : F'.comp E'.grading = -E'.grading.comp F')
    (hF'_adj : F'.adj = F')
    (hF'_sq : F'.comp F' = Adjointable.id B E'.carrier)
    (hF'_comm : ∀ c : ℂ, F'.comp (E'.leftAct c) - (E'.leftAct c).comp F' ∈
      compactClosedStarIdeal B E'.carrier)
    (hF'_l : ∀ c : ℂ, (E'.leftAct c).comp (F' - E'.op) ∈ compactClosedStarIdeal B E'.carrier)
    (hF'_r : ∀ c : ℂ, (F' - E'.op).comp (E'.leftAct c) ∈ compactClosedStarIdeal B E'.carrier)
    (U : AdjointableEquiv B E.carrier E'.carrier)
    (hU_grad : U.toAdjointable.comp E.grading = E'.grading.comp U.toAdjointable)
    (hU_left : ∀ c : ℂ, U.toAdjointable.comp (E.leftAct c) = (E'.leftAct c).comp U.toAdjointable)
    (hU_op : U.toAdjointable.comp E.op = F'.comp U.toAdjointable) :
    KK.mk E' = KK.mk E := by
  let E'' : KasparovBimodule ℂ B :=
    { E' with
      op := F'
      op_odd := hF'_odd
      selfAdj_compact := fun c => kasparov_selfAdj_zero (E'.leftAct c) F' hF'_adj
      sq_sub_one_compact := fun c => kasparov_sq_sub_one_zero (E'.leftAct c) F' hF'_sq
      comm_compact := hF'_comm }
  have h1 : KasparovBimodule.UnitaryEquiv E E'' := ⟨U, hU_grad, hU_left, hU_op⟩
  have h2 := KasparovBimodule.homotopic_replaceOp_of_compact E' F' hF'_odd hF'_l hF'_r
  exact (Quotient.sound h2).trans (KK.mk_eq_of_unitaryEquiv h1).symm

private lemma kk_fredholmPair_conj_unitary_aux {n : ℕ} (p : Mat n (Unitization ℂ B))
    (hp : IsStarProjection p) (u : unitary (Mat n (Unitization ℂ B)))
    (U1 U2 : Adjointable B (StdFinite n B) (StdFinite n B))
    (hU1_def : U1 = unitizationMatAction n u.1)
    (hU2_def : U2 = unitizationMatAction n (unitaryMapMat (unitizationScalarHom B) u).1)
    (U : AdjointableEquiv B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)))
    (hU_def : U.toAdjointable = diagOp U1 U2)
    (F' : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)))
    (hF'_def : F' = U.toAdjointable.comp (swapOp.comp U.symm.toAdjointable))
    (hF'_sub : F' - swapOp ∈
      compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B)))
    (hF'_odd : F'.comp (diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))) =
      -(diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))).comp F')
    (hF'adj : F'.adj = F')
    (hF'sq : F'.comp F' = Adjointable.id B (DirectSumMod B (StdFinite n B) (StdFinite n B))) :
    KK.mk (fredholmPair (u.1 * p * star u.1) (isStarProjection_conj_unitary hp u)) =
      KK.mk (fredholmPair p hp) :=
  kk_mk_eq_of_unitary_and_compact (fredholmPair p hp)
    (fredholmPair (u.1 * p * star u.1) (isStarProjection_conj_unitary hp u))
    F' hF'_odd hF'adj hF'sq
    (conj_unitary_comm_compact n (u.1 * p * star u.1) F' hF'_sub)
    (fun c => (compactClosedStarIdeal _ _).mul_mem_left _ hF'_sub)
    (fun c => (compactClosedStarIdeal _ _).mul_mem_right hF'_sub _)
    U
    (conj_unitary_grading_comm U1 U2 U hU_def)
    (fun c => conj_unitary_leftAct_comm p u U1 U2 hU1_def hU2_def U hU_def c)
    (Adjointable.ext fun x => by
      rw [hF'_def]
      exact congrArg (fun y => U (swapOp y)) (U.left_inv x).symm)

lemma kk_fredholmPair_conj_unitary {n : ℕ} (p : Mat n (Unitization ℂ B))
    (hp : IsStarProjection p) (u : unitary (Mat n (Unitization ℂ B))) :
    KK.mk (fredholmPair (u.1 * p * star u.1) (isStarProjection_conj_unitary hp u)) =
      KK.mk (fredholmPair p hp) := by
  let sB := unitizationScalarHom B
  let uS : unitary (Mat n (Unitization ℂ B)) := unitaryMapMat sB u
  let U1 := unitizationMatAction n u.1
  let U2 := unitizationMatAction n uS.1
  have hU1 : U1.adj.comp U1 = Adjointable.id B (StdFinite n B) ∧
      U1.comp U1.adj = Adjointable.id B (StdFinite n B) := by
    have h := Unitary.mem_iff.mp u.2
    exact ⟨by rw [show U1.adj.comp U1 = star (unitizationMatAction n u.1) * unitizationMatAction n u.1 from rfl,
                  ← map_star, ← map_mul, h.1, map_one]; rfl,
           by rw [show U1.comp U1.adj = unitizationMatAction n u.1 * star (unitizationMatAction n u.1) from rfl,
                  ← map_star, ← map_mul, h.2, map_one]; rfl⟩
  have hU2 : U2.adj.comp U2 = Adjointable.id B (StdFinite n B) ∧
      U2.comp U2.adj = Adjointable.id B (StdFinite n B) := by
    have h := Unitary.mem_iff.mp uS.2
    exact ⟨by rw [show U2.adj.comp U2 = star (unitizationMatAction n uS.1) * unitizationMatAction n uS.1 from rfl,
                  ← map_star, ← map_mul, h.1, map_one]; rfl,
           by rw [show U2.comp U2.adj = unitizationMatAction n uS.1 * star (unitizationMatAction n uS.1) from rfl,
                  ← map_star, ← map_mul, h.2, map_one]; rfl⟩
  let U : AdjointableEquiv B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)) :=
    { toAdjointable := diagOp U1 U2
      adj_comp_self := by rw [diagOp_adj, diagOp_comp, hU1.1, hU2.1, diagOp_id]
      self_comp_adj := by rw [diagOp_adj, diagOp_comp, hU1.2, hU2.2, diagOp_id] }
  let F' : Adjointable B (DirectSumMod B (StdFinite n B) (StdFinite n B))
      (DirectSumMod B (StdFinite n B) (StdFinite n B)) :=
    U.toAdjointable.comp (swapOp.comp U.symm.toAdjointable)
  have hK : U1.comp U2.adj - Adjointable.id B (StdFinite n B) ∈
      compactClosedStarIdeal B (StdFinite n B) := by
    have hdiff : U1.comp U2.adj - Adjointable.id B (StdFinite n B) =
        unitizationMatAction n (u.1 * star uS.1 - mapMat n sB (u.1 * star uS.1)) := by
      have hsc : mapMat n sB (u.1 * star uS.1) = 1 := by
        rw [map_mul, map_star]
        change uS.1 * star (mapMat n sB (mapMat n sB u.1)) = 1
        have hidem : mapMat n sB (mapMat n sB u.1) = uS.1 := Matrix.ext fun i j => by
          simp [sB, uS, mapMat_apply, unitizationScalarHom_apply]
        rw [hidem, (Unitary.mem_iff.mp uS.2).2]
      rw [hsc, map_sub, map_mul, map_star, map_one]; rfl
    rw [hdiff]; exact unitizationMatAction_sub_scalar_mem_compact n _
  have hF'_app : ∀ x, F' x = (WithCStarModule.equiv Bᵐᵒᵖ _).symm (U1 (U2.adj x.snd), U2 (U1.adj x.fst)) :=
    fun x => by
      dsimp only [F']
      rw [Adjointable.comp_apply, Adjointable.comp_apply,
        show U.symm.toAdjointable = diagOp U1.adj U2.adj from diagOp_adj U1 U2]
      refine (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext ?_ ?_)
      · change ((diagOp U1 U2).toFun (swapOp.toFun ((diagOp U1.adj U2.adj).toFun x))).1 = U1 (U2.adj x.snd)
        rw [diagOp_fst_val]; change U1 ((diagOp U1.adj U2.adj).toFun x).2 = U1 (U2.adj x.snd); rw [diagOp_snd_val]
      · change ((diagOp U1 U2).toFun (swapOp.toFun ((diagOp U1.adj U2.adj).toFun x))).2 = U2 (U1.adj x.fst)
        rw [diagOp_snd_val]; change U2 ((diagOp U1.adj U2.adj).toFun x).1 = U2 (U1.adj x.fst); rw [diagOp_fst_val]
  have hF'_sub : F' - swapOp ∈
      compactClosedStarIdeal B (DirectSumMod B (StdFinite n B) (StdFinite n B)) :=
    conj_unitary_sub_swap_compact U1 U2 F' hK hF'_app
  have hF'_odd := conj_unitary_op_odd U1 U2 F' hF'_app
  have hF'adj : F'.adj = F' := by
    change (U.toAdjointable.comp (swapOp.comp U.symm.toAdjointable)).adj =
      U.toAdjointable.comp (swapOp.comp U.symm.toAdjointable)
    rw [Adjointable.adj_comp, Adjointable.adj_comp, swapOp_adj,
      show U.symm.toAdjointable.adj = U.toAdjointable from Adjointable.adj_adj U.toAdjointable]
    exact Adjointable.ext fun x => rfl
  have hF'sq : F'.comp F' = Adjointable.id B (DirectSumMod B (StdFinite n B) (StdFinite n B)) :=
    Adjointable.ext fun x => by
      rw [Adjointable.comp_apply]
      change U (swapOp (U.symm (U (swapOp (U.symm x))))) = x
      rw [U.left_inv,
        show swapOp (swapOp (U.symm x)) = U.symm x from
          congrArg (fun T => T (U.symm x)) (swapOp_comp_self (B := B) (E := StdFinite n B)),
        U.right_inv]
  exact kk_fredholmPair_conj_unitary_aux p hp u U1 U2 rfl rfl U rfl F' rfl hF'_sub hF'_odd hF'adj hF'sq

lemma kk_fredholmPair_diagSum {m n : ℕ}
    (p : Mat m (Unitization ℂ B)) (hp : IsStarProjection p)
    (q : Mat n (Unitization ℂ B)) (hq : IsStarProjection q) :
    KK.mk (fredholmPair (diagSum p q) (isStarProjection_diagSum hp hq)) =
      KK.mk (fredholmPair p hp) + KK.mk (fredholmPair q hq) := by
  let splitFin : AdjointableEquiv B (StdFinite (m + n) B)
      (DirectSumMod B (StdFinite m B) (StdFinite n B)) :=
    { toAdjointable :=
        { toFun := fun v => (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => v (Fin.castAdd n i),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => v (Fin.natAdd m j))
          adjointFun := fun p => (WithCStarModule.equiv Bᵐᵒᵖ (Fin (m + n) → Bᵐᵒᵖ)).symm
            (Fin.addCases (motive := fun _ => Bᵐᵒᵖ)
              (fun i => (WithCStarModule.equiv Bᵐᵒᵖ _ p).1 i)
              (fun j => (WithCStarModule.equiv Bᵐᵒᵖ _ p).2 j))
          inner_map_left := fun v p => by
            simp only [innerR, WithCStarModule.prod_inner, MulOpposite.unop_add,
              WithCStarModule.pi_inner, WithCStarModule.equiv_symm_pi_apply,
              WithCStarModule.inner_def, Finset.unop_sum,
              MulOpposite.unop_mul, MulOpposite.unop_star]
            rw [Fin.sum_univ_add]
            refine congrArg₂ (· + ·) ?_ ?_
            · refine Finset.sum_congr rfl fun k _ => ?_
              simp [Fin.addCases_left]
            · refine Finset.sum_congr rfl fun k _ => ?_
              simp [Fin.addCases_right] }
      adj_comp_self := Adjointable.ext fun v =>
        (WithCStarModule.equiv Bᵐᵒᵖ (Fin (m + n) → Bᵐᵒᵖ)).injective (funext fun k => by
          induction k using Fin.addCases with
          | left i =>
            change Fin.addCases (motive := fun _ => Bᵐᵒᵖ) _ _ (Fin.castAdd n i) = v (Fin.castAdd n i)
            exact Fin.addCases_left i
          | right j =>
            change Fin.addCases (motive := fun _ => Bᵐᵒᵖ) _ _ (Fin.natAdd m j) = v (Fin.natAdd m j)
            exact Fin.addCases_right j)
      self_comp_adj := Adjointable.ext fun p =>
        (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
          ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).injective (funext fun i => by
            change Fin.addCases (motive := fun _ => Bᵐᵒᵖ) _ _ (Fin.castAdd n i) = _
            exact Fin.addCases_left i))
          ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun j => by
            change Fin.addCases (motive := fun _ => Bᵐᵒᵖ) _ _ (Fin.natAdd m j) = _
            exact Fin.addCases_right j))) }
  let a1 := directSumAssocEquiv (B := B) (E₁ := StdFinite m B) (E₂ := StdFinite n B)
    (E₃ := DirectSumMod B (StdFinite m B) (StdFinite n B))
  let a2 := directSumAssocEquiv (B := B) (E₁ := StdFinite n B) (E₂ := StdFinite m B) (E₃ := StdFinite n B)
  let a3 := directSumAssocEquiv (B := B) (E₁ := StdFinite m B) (E₂ := StdFinite n B) (E₃ := StdFinite n B)
  let a4 := directSumAssocEquiv (B := B) (E₁ := StdFinite m B) (E₂ := StdFinite m B)
    (E₃ := DirectSumMod B (StdFinite n B) (StdFinite n B))
  let U := (directSumMapEquiv splitFin splitFin).trans
    (a1.trans
      ((directSumMapEquiv (AdjointableEquiv.refl B _)
        ((a2.symm.trans
          (directSumMapEquiv (directSumCommEquiv (B := B) (E₁ := StdFinite n B) (E₂ := StdFinite m B))
            (AdjointableEquiv.refl B _))).trans
          a3)).trans
        a4.symm))
  exact KK.mk_eq_of_unitaryEquiv ⟨U,
    Adjointable.ext fun (x : DirectSumMod B (StdFinite (m + n) B) (StdFinite (m + n) B)) => by
      let gMN := diagOp (Adjointable.id B (StdFinite (m + n) B)) (-Adjointable.id B (StdFinite (m + n) B))
      let gM := diagOp (Adjointable.id B (StdFinite m B)) (-Adjointable.id B (StdFinite m B))
      let gN := diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))
      change (WithCStarModule.equiv Bᵐᵒᵖ _).symm
          ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => (gMN x).1 (Fin.castAdd n i),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => (gMN x).2 (Fin.castAdd n i)),
           (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => (gMN x).1 (Fin.natAdd m j),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => (gMN x).2 (Fin.natAdd m j))) =
        diagOp gM gN ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
          ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => x.1 (Fin.castAdd n i),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => x.2 (Fin.castAdd n i)),
           (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => x.1 (Fin.natAdd m j),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => x.2 (Fin.natAdd m j))))
      refine directSum_ext ?_ ?_
      · refine directSum_ext ?_ ?_
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).injective; funext i
          simp [gMN, gM, diagOp, blockOp]
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).injective; funext i
          simp [gMN, gM, diagOp, blockOp]
      · refine directSum_ext ?_ ?_
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective; funext j
          simp [gMN, gN, diagOp, blockOp]
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective; funext j
          simp [gMN, gN, diagOp, blockOp],
    fun c => Adjointable.ext fun (x : DirectSumMod B (StdFinite (m + n) B) (StdFinite (m + n) B)) => by
      have hact : ∀ (r : ℕ) (M : Mat r (Unitization ℂ B)) (v : StdFinite r B) (k : Fin r),
          (unitizationMatAction r M v k).unop =
            ∑ l : Fin r, ((M k l).fst • (v l).unop + (M k l).snd * (v l).unop) :=
        fun _ _ _ _ => rfl
      let aMN := c • diagOp (unitizationMatAction (m + n) (diagSum p q))
        (unitizationMatAction (m + n) (mapMat (m + n) (unitizationScalarHom B) (diagSum p q)))
      let aM := c • diagOp (unitizationMatAction m p)
        (unitizationMatAction m (mapMat m (unitizationScalarHom B) p))
      let aN := c • diagOp (unitizationMatAction n q)
        (unitizationMatAction n (mapMat n (unitizationScalarHom B) q))
      change (WithCStarModule.equiv Bᵐᵒᵖ _).symm
          ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => (aMN x).1 (Fin.castAdd n i),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => (aMN x).2 (Fin.castAdd n i)),
           (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => (aMN x).1 (Fin.natAdd m j),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => (aMN x).2 (Fin.natAdd m j))) =
        diagOp aM aN ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
          ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => x.1 (Fin.castAdd n i),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => x.2 (Fin.castAdd n i)),
           (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => x.1 (Fin.natAdd m j),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => x.2 (Fin.natAdd m j))))
      refine directSum_ext ?_ ?_
      · refine directSum_ext ?_ ?_
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).injective; funext i
          apply MulOpposite.unop_injective
          simp only [aMN, aM, diagOp, blockOp, Adjointable.smul_apply, Adjointable.add_apply,
            Adjointable.zero_apply, add_zero, zero_add, Equiv.apply_symm_apply,
            Prod.smul_fst, Prod.smul_snd, WithCStarModule.equiv_symm_pi_apply,
            Pi.smul_apply, MulOpposite.unop_smul]
          change c • (unitizationMatAction (m + n) (diagSum p q) x.1 (Fin.castAdd n i)).unop =
            c • (unitizationMatAction m p ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun k => x.1 (Fin.castAdd n k)) i).unop
          rw [hact, hact]; congr 1; rw [Fin.sum_univ_add]; simp [diagSum, rectDiagSum]
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).injective; funext i
          apply MulOpposite.unop_injective
          simp only [aMN, aM, diagOp, blockOp, Adjointable.smul_apply, Adjointable.add_apply,
            Adjointable.zero_apply, add_zero, zero_add, Equiv.apply_symm_apply,
            Prod.smul_fst, Prod.smul_snd, WithCStarModule.equiv_symm_pi_apply,
            Pi.smul_apply, MulOpposite.unop_smul]
          change c • (unitizationMatAction (m + n) (mapMat (m + n) (unitizationScalarHom B) (diagSum p q)) x.2 (Fin.castAdd n i)).unop =
            c • (unitizationMatAction m (mapMat m (unitizationScalarHom B) p) ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun k => x.2 (Fin.castAdd n k)) i).unop
          rw [hact, hact]; congr 1; rw [Fin.sum_univ_add]; simp [diagSum, rectDiagSum, mapMat_apply]
      · refine directSum_ext ?_ ?_
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective; funext j
          apply MulOpposite.unop_injective
          simp only [aMN, aN, diagOp, blockOp, Adjointable.smul_apply, Adjointable.add_apply,
            Adjointable.zero_apply, add_zero, zero_add, Equiv.apply_symm_apply,
            Prod.smul_fst, Prod.smul_snd, WithCStarModule.equiv_symm_pi_apply,
            Pi.smul_apply, MulOpposite.unop_smul]
          change c • (unitizationMatAction (m + n) (diagSum p q) x.1 (Fin.natAdd m j)).unop =
            c • (unitizationMatAction n q ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun k => x.1 (Fin.natAdd m k)) j).unop
          rw [hact, hact]; congr 1; rw [Fin.sum_univ_add]; simp [diagSum, rectDiagSum]
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective; funext j
          apply MulOpposite.unop_injective
          simp only [aMN, aN, diagOp, blockOp, Adjointable.smul_apply, Adjointable.add_apply,
            Adjointable.zero_apply, add_zero, zero_add, Equiv.apply_symm_apply,
            Prod.smul_fst, Prod.smul_snd, WithCStarModule.equiv_symm_pi_apply,
            Pi.smul_apply, MulOpposite.unop_smul]
          change c • (unitizationMatAction (m + n) (mapMat (m + n) (unitizationScalarHom B) (diagSum p q)) x.2 (Fin.natAdd m j)).unop =
            c • (unitizationMatAction n (mapMat n (unitizationScalarHom B) q) ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun k => x.2 (Fin.natAdd m k)) j).unop
          rw [hact, hact]; congr 1; rw [Fin.sum_univ_add]; simp [diagSum, rectDiagSum, mapMat_apply],
    Adjointable.ext fun x => by
      change (WithCStarModule.equiv Bᵐᵒᵖ _).symm
          ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => (swapOp x).1 (Fin.castAdd n i),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => (swapOp x).2 (Fin.castAdd n i)),
           (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => (swapOp x).1 (Fin.natAdd m j),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => (swapOp x).2 (Fin.natAdd m j))) =
        diagOp swapOp swapOp ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
          ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => x.1 (Fin.castAdd n i),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).symm fun i => x.2 (Fin.castAdd n i)),
           (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => x.1 (Fin.natAdd m j),
             (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun j => x.2 (Fin.natAdd m j))))
      apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective; refine Prod.ext ?_ ?_
      · apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective; refine Prod.ext ?_ ?_
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).injective; funext i
          simp [diagOp_fst_val, diagOp_snd_val, swapOp, blockOp]
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)).injective; funext i
          simp [diagOp_fst_val, diagOp_snd_val, swapOp, blockOp]
      · apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective; refine Prod.ext ?_ ?_
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective; funext j
          simp [diagOp_fst_val, diagOp_snd_val, swapOp, blockOp]
        · apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective; funext j
          simp [diagOp_fst_val, diagOp_snd_val, swapOp, blockOp]⟩

lemma kk_fredholmPair_zero (k : ℕ) :
    KK.mk (fredholmPair (0 : Mat k (Unitization ℂ B)) (IsStarProjection.zero _)) = 0 :=
  KK.mk_zero_of_isDegenerate fun c =>
    have hz : diagOp (unitizationMatAction (B := B) k 0)
        (unitizationMatAction (B := B) k (mapMat k (unitizationScalarHom B) 0)) = 0 := by
      rw [map_zero, map_zero, map_zero, diagOp_zero]
    ⟨by change (c • diagOp (unitizationMatAction (B := B) k 0) _).comp _ = 0
        rw [hz, smul_zero]; exact Adjointable.ext fun _ => rfl,
     by change (c • diagOp (unitizationMatAction (B := B) k 0) _).comp _ = 0
        rw [hz, smul_zero]; exact Adjointable.ext fun _ => rfl,
     by change (swapOp (B := B) (E := StdFinite k B)).comp
            (c • diagOp (unitizationMatAction (B := B) k 0) _) -
          (c • diagOp (unitizationMatAction (B := B) k 0) _).comp
            (swapOp (B := B) (E := StdFinite k B)) = 0
        rw [hz, smul_zero]
        exact Adjointable.ext fun x => by
          have h1 : (swapOp (B := B) (E := StdFinite k B)).comp
              (0 : Adjointable B (DirectSumMod B (StdFinite k B) (StdFinite k B))
                (DirectSumMod B (StdFinite k B) (StdFinite k B))) = 0 :=
            Adjointable.ext fun _ => swapOp.map_zero
          have h2 : (0 : Adjointable B (DirectSumMod B (StdFinite k B) (StdFinite k B))
              (DirectSumMod B (StdFinite k B) (StdFinite k B))).comp swapOp = 0 :=
            Adjointable.ext fun _ => rfl
          rw [h1, h2]
          exact congrArg (fun T : Adjointable B (DirectSumMod B (StdFinite k B) (StdFinite k B))
            (DirectSumMod B (StdFinite k B) (StdFinite k B)) => T x) (sub_self 0)⟩

/-- The `VMonoid` homomorphism sending a projection `p ∈ M_n(B⁺)` to `[fredholmPair p] ∈ KK(ℂ, B)`. -/
noncomputable def vMonoidToKK : VMonoid (Unitization ℂ B) →+ KK ℂ B where
  toFun := Quotient.lift (fun p : ProjInf (Unitization ℂ B) => KK.mk (fredholmPair p.2.1 p.2.2))
    fun p q hpq => by
      obtain ⟨v, hv1, hv2⟩ := hpq
      let P : Mat (p.1 + q.1) (Unitization ℂ B) := diagSum p.2.1 (0 : Mat q.1 (Unitization ℂ B))
      let Q : Mat (p.1 + q.1) (Unitization ℂ B) := diagSum (0 : Mat p.1 (Unitization ℂ B)) q.2.1
      have hP : IsStarProjection P := isStarProjection_diagSum p.2.2 (IsStarProjection.zero _)
      have hQ : IsStarProjection Q := isStarProjection_diagSum (IsStarProjection.zero _) q.2.2
      let W : Mat (p.1 + q.1) (Unitization ℂ B) :=
        (Matrix.fromBlocks (0 : Mat p.1 _) (0 : Matrix (Fin p.1) (Fin q.1) _)
          v (0 : Mat q.1 _)).reindex finSumFinEquiv finSumFinEquiv
      have hmv : MvNEq P Q := by
        refine ⟨W, ?_, ?_⟩
        · change Wᴴ * W = P
          rw [show Wᴴ = (Matrix.fromBlocks 0 vᴴ 0 0).reindex finSumFinEquiv finSumFinEquiv by
            rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose]; simp]
          rw [reindex_finSumFinEquiv_mul, Matrix.fromBlocks_multiply]
          simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hv1]
          exact Matrix.ext fun i j => by
            cases i using Fin.addCases with
            | left i => cases j using Fin.addCases with
              | left j => simp [P, diagSum, rectDiagSum, finSumFinEquiv]
              | right j => simp [P, diagSum, rectDiagSum, finSumFinEquiv]
            | right i => cases j using Fin.addCases with
              | left j => simp [P, diagSum, rectDiagSum, finSumFinEquiv]
              | right j => simp [P, diagSum, rectDiagSum, finSumFinEquiv]
        · change W * Wᴴ = Q
          rw [show Wᴴ = (Matrix.fromBlocks 0 vᴴ 0 0).reindex finSumFinEquiv finSumFinEquiv by
            rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose]; simp]
          rw [reindex_finSumFinEquiv_mul, Matrix.fromBlocks_multiply]
          simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, hv2]
          exact Matrix.ext fun i j => by
            cases i using Fin.addCases with
            | left i => cases j using Fin.addCases with
              | left j => simp [Q, diagSum, rectDiagSum, finSumFinEquiv]
              | right j => simp [Q, diagSum, rectDiagSum, finSumFinEquiv]
            | right i => cases j using Fin.addCases with
              | left j => simp [Q, diagSum, rectDiagSum, finSumFinEquiv]
              | right j => simp [Q, diagSum, rectDiagSum, finSumFinEquiv]
      obtain ⟨u, hu⟩ := MvNEq.unitaryEq_diagSum_zero hP hQ hmv
      have hp_pad : KK.mk (fredholmPair p.2.1 p.2.2) =
          KK.mk (fredholmPair (diagSum P (0 : Mat (p.1 + q.1) (Unitization ℂ B)))
            (isStarProjection_diagSum hP (IsStarProjection.zero _))) := by
        rw [kk_fredholmPair_diagSum P hP 0 (IsStarProjection.zero _),
          kk_fredholmPair_diagSum p.2.1 p.2.2 0 (IsStarProjection.zero _),
          kk_fredholmPair_zero, kk_fredholmPair_zero, add_zero, add_zero]
      have hq_pad : KK.mk (fredholmPair q.2.1 q.2.2) =
          KK.mk (fredholmPair (diagSum Q (0 : Mat (p.1 + q.1) (Unitization ℂ B)))
            (isStarProjection_diagSum hQ (IsStarProjection.zero _))) := by
        rw [kk_fredholmPair_diagSum Q hQ 0 (IsStarProjection.zero _),
          kk_fredholmPair_diagSum 0 (IsStarProjection.zero _) q.2.1 q.2.2,
          kk_fredholmPair_zero, kk_fredholmPair_zero, zero_add, add_zero]
      rw [hp_pad, hq_pad]
      have hconj := kk_fredholmPair_conj_unitary
        (diagSum P (0 : Mat (p.1 + q.1) (Unitization ℂ B)))
        (isStarProjection_diagSum hP (IsStarProjection.zero _)) u
      rw [← hconj]
      congr 1; simp only [hu]
  map_zero' := kk_fredholmPair_zero 0
  map_add' := Quotient.ind₂ fun p q => kk_fredholmPair_diagSum p.2.1 p.2.2 q.2.1 q.2.2

/-- The classical homomorphism `K₀(B) →+ KK(ℂ, B)`. -/
noncomputable def K0.toKK : K0 B →+ KK ℂ B :=
  (K0Unital.lift vMonoidToKK).comp (K0Unital.map (unitizationProjHom B)).ker.subtype

lemma K0.toKK_classOfSubScalar {n : ℕ} (p : Mat n (Unitization ℂ B)) (hp : IsStarProjection p) :
    K0.toKK (K0.classOfSubScalar p hp) = KK.mk (fredholmPair p hp) := by
  change K0Unital.lift vMonoidToKK (K0Unital.of (VMonoid.mk p hp) -
    K0Unital.of (VMonoid.mk (mapMat n (unitizationScalarHom B) p) (IsStarProjection.map hp _))) = _
  rw [map_sub, K0Unital.lift_of, K0Unital.lift_of]
  change KK.mk (fredholmPair p hp) -
    KK.mk (fredholmPair (mapMat n (unitizationScalarHom B) p) (IsStarProjection.map hp _)) = _
  rw [KK.mk_zero_of_isDegenerate (fredholmPair_scalar_isDegenerate p hp), sub_zero]

end K0ToKK

/-! ### Complemented submodules `RangeProj q` -/

section RangeProj

variable {B E : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [CompleteSpace E]

/-- The closed complemented right Hilbert `B`-submodule `q E = { x : E // q x = x }` cut out by a
self-adjoint projection `q ∈ ℒ_B(E)`. -/
def RangeProj (q : Adjointable B E E) (_hq : IsStarProjection q) : Type v :=
  { x : E // q x = x }

namespace RangeProj

variable {q : Adjointable B E E} {hq : IsStarProjection q}

omit [CompleteSpace E] in
lemma ext {x y : RangeProj q hq} (h : x.1 = y.1) : x = y := Subtype.ext h

omit [CompleteSpace E] in
instance instAddCommGroup : AddCommGroup (RangeProj q hq) where
  add x y := ⟨x.1 + y.1, by rw [q.map_add, x.2, y.2]⟩
  zero := ⟨0, q.map_zero⟩
  neg x := ⟨-x.1, by rw [q.map_neg, x.2]⟩
  sub x y := ⟨x.1 - y.1, by rw [q.map_sub, x.2, y.2]⟩
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.1 y.1)
  nsmul n x := ⟨n • x.1, by induction n with | zero => simp [q.map_zero] | succ n ih => rw [succ_nsmul, q.map_add, ih, x.2, ← succ_nsmul]⟩
  zsmul z x := ⟨z • x.1, by
    cases z with
    | ofNat n => simpa using (by induction n with | zero => simp [q.map_zero] | succ n ih => rw [succ_nsmul, q.map_add, ih, x.2, ← succ_nsmul] : q (n • x.1) = n • x.1)
    | negSucc n => simpa [negSucc_zsmul] using congrArg Neg.neg (by induction n + 1 with | zero => simp [q.map_zero] | succ m ih => rw [succ_nsmul, q.map_add, ih, x.2, ← succ_nsmul] : q ((n + 1) • x.1) = (n + 1) • x.1)⟩
  add_assoc x y z := ext (add_assoc x.1 y.1 z.1)
  zero_add x := ext (zero_add x.1)
  add_zero x := ext (add_zero x.1)
  nsmul_zero x := ext (zero_nsmul x.1)
  nsmul_succ n x := ext (succ_nsmul x.1 n)
  zsmul_zero' x := ext (zero_zsmul x.1)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.1)
  neg_add_cancel x := ext (neg_add_cancel x.1)
  add_comm x y := ext (add_comm x.1 y.1)

omit [CompleteSpace E] in
instance instSMulComplex : SMul ℂ (RangeProj q hq) :=
  ⟨fun c x => ⟨c • x.1, by rw [q.map_smul, x.2]⟩⟩

omit [CompleteSpace E] in
instance instModuleComplex : Module ℂ (RangeProj q hq) where
  one_smul x := ext (one_smul ℂ x.1)
  mul_smul c d x := ext (mul_smul c d x.1)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.1 y.1)
  add_smul c d x := ext (add_smul c d x.1)
  zero_smul x := ext (zero_smul ℂ x.1)

omit [CompleteSpace E] in
instance instNormedAddCommGroup : NormedAddCommGroup (RangeProj q hq) :=
  NormedAddCommGroup.induced (RangeProj q hq) E
    ({ toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl } : RangeProj q hq →+ E)
    Subtype.val_injective

omit [CompleteSpace E] in
instance instNormedSpace : NormedSpace ℂ (RangeProj q hq) where
  norm_smul_le c x := norm_smul_le c x.1

instance instCompleteSpace : CompleteSpace (RangeProj q hq) := by
  have hc : IsClosed { x : E | q x = x } := isClosed_eq (AddMonoidHomClass.continuous_of_bound q.toLinearMap.toAddMonoidHom ‖q‖ (Adjointable.opNorm_apply_le q)) continuous_id
  exact hc.completeSpace_coe

omit [CompleteSpace E] in
instance instSMulOp : SMul Bᵐᵒᵖ (RangeProj q hq) where
  smul b x := ⟨b • x.1, by
    change q (rsmul x.1 b.unop) = rsmul x.1 b.unop
    rw [q.map_rsmul, x.2]⟩

omit [CompleteSpace E] in
instance instInnerOp : Inner Bᵐᵒᵖ (RangeProj q hq) where
  inner x y := inner Bᵐᵒᵖ x.1 y.1

omit [CompleteSpace E] in
instance instCStarModule : CStarModule Bᵐᵒᵖ (RangeProj q hq) where
  inner_add_right := CStarModule.inner_add_right
  inner_self_nonneg := CStarModule.inner_self_nonneg
  inner_self {x} := by
    rw [show inner Bᵐᵒᵖ x x = inner Bᵐᵒᵖ x.1 x.1 from rfl, CStarModule.inner_self]
    exact ⟨fun h => ext h, fun h => congrArg Subtype.val h⟩
  inner_op_smul_right := CStarModule.inner_op_smul_right
  inner_smul_right_complex := CStarModule.inner_smul_right_complex
  star_inner x y := CStarModule.star_inner (A := Bᵐᵒᵖ) (E := E) x.1 y.1
  norm_eq_sqrt_norm_inner_self x := CStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ) (E := E) x.1

/-- Canonical inclusion `RangeProj q hq → E` with adjoint `y ↦ ⟨q y, _⟩`. -/
def incl (q : Adjointable B E E) (hq : IsStarProjection q) :
    Adjointable B (RangeProj q hq) E where
  toFun x := x.1
  adjointFun y := ⟨q y, congrArg (fun T => T y) (hq.isIdempotentElem.eq)⟩
  inner_map_left x y := by
    show innerR B x.1 y = innerR B x.1 (q y)
    have hqsa : q.adj = q := hq.isSelfAdjoint.star_eq
    calc innerR B x.1 y = innerR B (q x.1) y := by rw [x.2]
      _ = innerR B x.1 (q.adj y) := Adjointable.inner_map_left q x.1 y
      _ = innerR B x.1 (q y) := by rw [hqsa]

omit [CompleteSpace E] in
@[simp] lemma incl_adj_comp_incl (q : Adjointable B E E) (hq : IsStarProjection q) :
    (incl q hq).adj.comp (incl q hq) = Adjointable.id B (RangeProj q hq) :=
  Adjointable.ext fun x => Subtype.ext x.2

omit [CompleteSpace E] in
@[simp] lemma incl_comp_incl_adj (q : Adjointable B E E) (hq : IsStarProjection q) :
    (incl q hq).comp (incl q hq).adj = q :=
  Adjointable.ext fun x => by simp [incl, Adjointable.adj]

/-- `RangeProj q hq` is countably generated whenever `E` is. -/
lemma countablyGenerated (hE : CountablyGenerated B E) :
    CountablyGenerated B (RangeProj q hq) := by
  obtain ⟨g, hg⟩ := hE
  let gq : ℕ → RangeProj q hq := fun n => ⟨q (g n), congrArg (fun T => T (g n)) (hq.isIdempotentElem.eq)⟩
  refine ⟨gq, ?_⟩
  intro x
  let S := Submodule.span ℂ { y : RangeProj q hq | ∃ (n : ℕ) (b : B), y = rsmul (gq n) b }
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.mp (hg x.1) ε hε
  let mkR (a : E) : RangeProj q hq := ⟨q a, congrArg (fun T => T a) (hq.isIdempotentElem.eq)⟩
  have hlift : mkR s ∈ S := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨n, b, rfl⟩
      refine Submodule.subset_span ⟨n, b, Subtype.ext ?_⟩
      exact q.map_rsmul (g n) b
    · have h0 : mkR 0 = 0 := Subtype.ext q.map_zero
      rw [h0]; exact S.zero_mem
    · rintro a b _ _ ha hb
      have hadd : mkR (a + b) = mkR a + mkR b := Subtype.ext (q.map_add a b)
      rw [hadd]; exact S.add_mem ha hb
    · rintro c a _ ha
      have hsm : mkR (c • a) = c • mkR a := Subtype.ext (q.map_smul c a)
      rw [hsm]; exact S.smul_mem c ha
  refine ⟨mkR s, hlift, ?_⟩
  rw [dist_eq_norm] at hd ⊢
  change ‖x.1 - q s‖ < ε
  rw [← x.2, ← q.map_sub]
  have hnq : ‖q‖ ≤ 1 := by
    rcases eq_or_lt_of_le (norm_nonneg q) with h0 | hpos
    · linarith
    · have hsq : ‖q‖ * ‖q‖ = ‖q‖ := by
        rw [← CStarRing.norm_star_mul_self, hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
      exact le_of_mul_le_mul_right (by linarith : ‖q‖ * ‖q‖ ≤ 1 * ‖q‖) hpos
  exact (Adjointable.opNorm_apply_le q (x.1 - s)).trans_lt (by nlinarith [norm_nonneg (x.1 - s)])

/-- Naturality of `RangeProj` under pushforward:
`RangeProj q ⊗_ψ B' ≃ RangeProj (pushforwardOp ψ q)`. -/
noncomputable def pushforwardEquiv {B' : Type v}
    [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
    (ψ : B →⋆ₙₐ[ℂ] B') (q : Adjointable B E E) (hq : IsStarProjection q)
    (q' : Adjointable B' (Pushforward B B' E ψ) (Pushforward B B' E ψ))
    (hq' : IsStarProjection q') (heq : q' = pushforwardOp ψ q) :
    AdjointableEquiv B'
      (Pushforward B B' (RangeProj q hq) ψ)
      (RangeProj q' hq') := by
  let j := pushforwardOp ψ (incl q hq)
  have hj_iso : j.adj.comp j = Adjointable.id B' _ := by
    rw [← pushforwardOp_adj, ← pushforwardOp_comp, incl_adj_comp_incl, pushforwardOp_id]
  have hj_rng : j.comp j.adj = q' := by
    rw [heq, ← pushforwardOp_adj, ← pushforwardOp_comp, incl_comp_incl_adj]
  exact
    { toAdjointable :=
        { toFun := fun x => ⟨j x, by
            change q' (j x) = j x
            rw [← hj_rng]; change j (j.adj (j x)) = j x
            have hx : j.adj (j x) = x := congrArg (fun T => T x) hj_iso
            exact congrArg j hx⟩
          adjointFun := fun y => j.adj y.1
          inner_map_left := fun x y => by
            change innerR B' (j x) y.1 = innerR B' x (j.adj y.1)
            exact Adjointable.inner_map_left j x y.1 }
      adj_comp_self := Adjointable.ext fun x => congrArg (fun T => T x) hj_iso
      self_comp_adj := Adjointable.ext fun y => Subtype.ext (by
        change j (j.adj y.1) = y.1
        exact (congrArg (fun T => T y.1) hj_rng).trans y.2) }

end RangeProj

end RangeProj

/-! ### The Fredholm index and `KK.toK0 : KK ℂ B →+ K0 B` -/

section KKToK0

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [IsSigmaUnital B]

/-- Canonical linear lift evaluating `StdHilbert C([0,1], B)` at `t`. -/
noncomputable def stdHilbertEvalLift (t : unitInterval) :
    { F : Pushforward C(unitInterval, B) B (StdHilbert C(unitInterval, B)) (evalHom B t) →ₗ[ℂ] StdHilbert B //
      (∀ (x : StdHilbert C(unitInterval, B)) (b : B) (n : ℕ),
        (F (pushTmul (evalHom B t) x b)).seq n = x.seq n t * b) ∧
      (∀ (z₁ z₂ : Pushforward C(unitInterval, B) B (StdHilbert C(unitInterval, B)) (evalHom B t)),
        innerR B (F z₁) (F z₂) = innerR B z₁ z₂) ∧
      (∀ (z : Pushforward C(unitInterval, B) B (StdHilbert C(unitInterval, B)) (evalHom B t)) (b : B),
        F (rsmul z b) = rsmul (F z) b) } := by
  let evL : C(unitInterval, B) →L[ℂ] B :=
    { toLinearMap :=
        { toFun := evalHom B t
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_eval_const t }
  let f : StdHilbert C(unitInterval, B) →ₗ[ℂ] StdHilbert B :=
    { toFun := fun v => ⟨fun n => v.seq n t,
        (v.summable_inner.hasSum.map evL.toAddMonoidHom evL.continuous).summable⟩
      map_add' := fun _ _ => StdHilbert.ext fun _ => rfl
      map_smul' := fun _ _ => StdHilbert.ext fun _ => rfl }
  have hinner : ∀ v w : StdHilbert C(unitInterval, B),
      innerR B (f v) (f w) = evalHom B t (innerR C(unitInterval, B) v w) := fun v w => by
    rw [StdHilbert.innerR_eq, StdHilbert.innerR_eq]
    have hs := StdHilbert.summable_inner_pair v w
    exact (hs.hasSum.map evL.toAddMonoidHom evL.continuous).tsum_eq
  let L : StdHilbert C(unitInterval, B) →ₗ[ℂ] B →ₗ[ℂ] StdHilbert B :=
    { toFun := fun v =>
        { toFun := fun b => rsmul (f v) b
          map_add' := fun b₁ b₂ => StdHilbert.ext fun _ => mul_add _ _ _
          map_smul' := fun c b => StdHilbert.ext fun _ => mul_smul_comm c _ _ }
      map_add' := fun v w => LinearMap.ext fun b => StdHilbert.ext fun _ => add_mul _ _ _
      map_smul' := fun c v => LinearMap.ext fun b => StdHilbert.ext fun _ => smul_mul_assoc c _ _ }
  have h := pushforwardLift (evalHom B t) L fun x₁ x₂ b₁ b₂ => by
    change innerR B (rsmul (f x₁) b₁) (rsmul (f x₂) b₂) =
      star b₁ * evalHom B t (innerR C(unitInterval, B) x₁ x₂) * b₂
    rw [innerR_rsmul_left, innerR_rsmul_right, hinner, mul_assoc]
  exact ⟨h.1,
    fun x b n => congrArg (fun (u : StdHilbert B) => u.seq n) (h.2.1 x b),
    h.2.2.1,
    h.2.2.2⟩

/-- The naturality isomorphism `StdHilbert C([0,1], B) ⊗_{ev_t} B ≃ StdHilbert B`. -/
noncomputable def stdHilbertEvalEquiv (t : unitInterval) :
    AdjointableEquiv B
      (Pushforward C(unitInterval, B) B (StdHilbert C(unitInterval, B)) (evalHom B t))
      (StdHilbert B) := by
  let L := stdHilbertEvalLift (B := B) t
  refine equivOfIsometryDenseRange L.1 L.2.2.1 L.2.2.2 ?_
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (StdHilbert.tendsto_stdProj_apply y) (ε / 2) (by linarith)
  let s : StdHilbert C(unitInterval, B) :=
    ⟨fun n => if n < N then ContinuousMap.const unitInterval (y.seq n) else 0,
     summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
       simp only [Finset.mem_range] at hn; simp [hn]⟩
  let fs : StdHilbert B := StdHilbert.stdProj B N y
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (tendsto_rsmul_self_approx (B := B) (E := StdHilbert B) fs) (ε / 2) (by linarith)
  let e : B := cfcₙ (fun r : ℝ => r / (r + ((k + 1 : ℕ) : ℝ)⁻¹)) (innerR B fs fs)
  have hLs : L.1 (pushTmul (evalHom B t) s e) = rsmul fs e := StdHilbert.ext fun n => by
    rw [L.2.1]
    change (if n < N then ContinuousMap.const unitInterval (y.seq n) else 0) t * e = (if n < N then y.seq n else 0) * e
    by_cases hn : n < N <;> simp [hn]
  refine ⟨L.1 (pushTmul (evalHom B t) s e), ⟨_, rfl⟩, ?_⟩
  rw [hLs, dist_eq_norm]
  calc ‖y - rsmul fs e‖
      = ‖(y - fs) + (fs - rsmul fs e)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖y - fs‖ + ‖fs - rsmul fs e‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add
        (by simpa [fs, dist_eq_norm, norm_sub_rev] using hN N le_rfl)
        (by
          have hkk := hk k le_rfl
          rw [dist_eq_norm, norm_sub_rev] at hkk
          exact hkk)
    _ = ε := add_halves ε

private lemma stdHilbertEvalEquiv_tmul (t : unitInterval)
    (x : StdHilbert C(unitInterval, B)) (b : B) (n : ℕ) :
    (stdHilbertEvalEquiv t (pushTmul (evalHom B t) x b)).seq n = x.seq n t * b :=
  (stdHilbertEvalLift (B := B) t).2.1 x b n

def mat1Unitary {R : Type v} [Ring R] [StarRing R] (u : unitary R) :
    unitary (Mat 1 R) :=
  let M : Mat 1 R := fun _ _ => u.1
  ⟨M, by
    constructor <;> refine Matrix.ext fun i j => ?_
    · change (star M * M) i j = (1 : Mat 1 R) i j
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      change star u.1 * u.1 = (1 : Mat 1 R) i j
      rw [(Unitary.mem_iff.mp u.2).1, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
    · change (M * star M) i j = (1 : Mat 1 R) i j
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      change u.1 * star u.1 = (1 : Mat 1 R) i j
      rw [(Unitary.mem_iff.mp u.2).2, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]⟩

/-- `calkinMk` yields a unitary in `Calkin B E` for any Fredholm operator `S ∈ ℒ(E)`. -/
noncomputable def calkinUnitaryOfFredholm {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E]
    (S : Adjointable B E E)
    (hL : S.adj.comp S - Adjointable.id B E ∈ compactClosedStarIdeal B E)
    (hR : S.comp S.adj - Adjointable.id B E ∈ compactClosedStarIdeal B E) :
    unitary (Calkin B E) :=
  ⟨calkinMk B E S, by
    constructor
    · change calkinMk B E (S.adj.comp S) = calkinMk B E (Adjointable.id B E)
      rw [← sub_eq_zero, ← map_sub]
      exact ((exact_compactIncl_calkinMk (B := B) (E := E)) _).mpr ⟨⟨_, hL⟩, rfl⟩
    · change calkinMk B E (S.comp S.adj) = calkinMk B E (Adjointable.id B E)
      rw [← sub_eq_zero, ← map_sub]
      exact ((exact_compactIncl_calkinMk (B := B) (E := E)) _).mpr ⟨⟨_, hR⟩, rfl⟩⟩

/-- Stabilized Fredholm index `index(S) ∈ K₀(B)` computed using explicit stabilization unitaries
`U₀ : E₀ ⊕ ℋ_B ≃ ℋ_B` and `U₁ : E₁ ⊕ ℋ_B ≃ ℋ_B`. -/
noncomputable def fredholmIndexWith {E₀ E₁ : Type v}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [SMul Bᵐᵒᵖ E₀] [CStarModule Bᵐᵒᵖ E₀]
    [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [CompleteSpace E₁]
    (S : Adjointable B E₀ E₁)
    (hL : S.adj.comp S - Adjointable.id B E₀ ∈ compactClosedStarIdeal B E₀)
    (hR : S.comp S.adj - Adjointable.id B E₁ ∈ compactClosedStarIdeal B E₁)
    (U₀ : AdjointableEquiv B (DirectSumMod B E₀ (StdHilbert B)) (StdHilbert B))
    (U₁ : AdjointableEquiv B (DirectSumMod B E₁ (StdHilbert B)) (StdHilbert B)) :
    K0 B :=
  let S' : Adjointable B (StdHilbert B) (StdHilbert B) :=
    U₁.toAdjointable.comp ((diagOp S (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable)
  have hL' : S'.adj.comp S' - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B) := by
    have heq : S'.adj.comp S' - Adjointable.id B (StdHilbert B) =
        U₀.toAdjointable.comp ((diagOp (S.adj.comp S - Adjointable.id B E₀) 0).comp U₀.symm.toAdjointable) :=
      Adjointable.ext fun x => by
        change U₀ ((diagOp S.adj (Adjointable.id _ _)) (U₁.symm (U₁ ((diagOp S (Adjointable.id _ _)) (U₀.symm x))))) - x =
          U₀ ((diagOp (S.adj.comp S - Adjointable.id _ _) 0) (U₀.symm x))
        rw [U₁.left_inv]
        have hx : x = U₀ (U₀.symm x) := (U₀.right_inv x).symm
        conv_lhs => arg 2; rw [hx]
        rw [← U₀.toAdjointable.map_sub]
        congr 1; apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
        ext <;> simp [diagOp, blockOp]
    rw [heq]
    exact comp_compact_comp_r _ _ (diagOp_mem_compact hL (compactClosedStarIdeal _ _).zero_mem)
  have hR' : S'.comp S'.adj - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B) := by
    have heq : S'.comp S'.adj - Adjointable.id B (StdHilbert B) =
        U₁.toAdjointable.comp ((diagOp (S.comp S.adj - Adjointable.id B E₁) 0).comp U₁.symm.toAdjointable) :=
      Adjointable.ext fun x => by
        change U₁ ((diagOp S (Adjointable.id _ _)) (U₀.symm (U₀ ((diagOp S.adj (Adjointable.id _ _)) (U₁.symm x))))) - x =
          U₁ ((diagOp (S.comp S.adj - Adjointable.id _ _) 0) (U₁.symm x))
        rw [U₀.left_inv]
        have hx : x = U₁ (U₁.symm x) := (U₁.right_inv x).symm
        conv_lhs => arg 2; rw [hx]
        rw [← U₁.toAdjointable.map_sub]
        congr 1; apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
        ext <;> simp [diagOp, blockOp]
    rw [heq]
    exact comp_compact_comp_r _ _ (diagOp_mem_compact hR (compactClosedStarIdeal _ _).zero_mem)
  let u := calkinUnitaryOfFredholm S' hL' hR'
  K0.compactEquiv B
    (K1.indexMap (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      compactIncl_injective calkinMk_surjective exact_compactIncl_calkinMk
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm (K1Unital.classOf (mat1Unitary u))))

/-- Independence of `fredholmIndexWith` from the choice of stabilization unitaries (by
`K1.exact_map_indexMap`). -/
lemma fredholmIndexWith_indep {E₀ E₁ : Type v}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [SMul Bᵐᵒᵖ E₀] [CStarModule Bᵐᵒᵖ E₀]
    [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [CompleteSpace E₁]
    (S : Adjointable B E₀ E₁)
    (hL : S.adj.comp S - Adjointable.id B E₀ ∈ compactClosedStarIdeal B E₀)
    (hR : S.comp S.adj - Adjointable.id B E₁ ∈ compactClosedStarIdeal B E₁)
    (U₀ U₀' : AdjointableEquiv B (DirectSumMod B E₀ (StdHilbert B)) (StdHilbert B))
    (U₁ U₁' : AdjointableEquiv B (DirectSumMod B E₁ (StdHilbert B)) (StdHilbert B)) :
    fredholmIndexWith S hL hR U₀ U₁ = fredholmIndexWith S hL hR U₀' U₁' := by
  let V₀ : unitary (Adjointable B (StdHilbert B) (StdHilbert B)) :=
    ⟨U₀'.toAdjointable.comp U₀.symm.toAdjointable,
      ⟨Adjointable.ext fun x => by change U₀ (U₀'.symm (U₀' (U₀.symm x))) = x; rw [U₀'.left_inv, U₀.right_inv],
       Adjointable.ext fun x => by change U₀' (U₀.symm (U₀ (U₀'.symm x))) = x; rw [U₀.left_inv, U₀'.right_inv]⟩⟩
  let V₁ : unitary (Adjointable B (StdHilbert B) (StdHilbert B)) :=
    ⟨U₁'.toAdjointable.comp U₁.symm.toAdjointable,
      ⟨Adjointable.ext fun x => by change U₁ (U₁'.symm (U₁' (U₁.symm x))) = x; rw [U₁'.left_inv, U₁.right_inv],
       Adjointable.ext fun x => by change U₁' (U₁.symm (U₁ (U₁'.symm x))) = x; rw [U₁.left_inv, U₁'.right_inv]⟩⟩
  let S' : Adjointable B (StdHilbert B) (StdHilbert B) := U₁.toAdjointable.comp ((diagOp S (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable)
  let S'' := U₁'.toAdjointable.comp ((diagOp S (Adjointable.id B (StdHilbert B))).comp U₀'.symm.toAdjointable)
  have hrel : S'' = V₁.1.comp (S'.comp (star V₀.1)) :=
    Adjointable.ext fun x => by
      change U₁' (diagOp S (Adjointable.id B (StdHilbert B)) (U₀'.symm x)) =
        U₁' (U₁.symm (U₁ (diagOp S (Adjointable.id B (StdHilbert B)) (U₀.symm (U₀ (U₀'.symm x))))))
      rw [U₀.left_inv, U₁.left_inv]
  let π := calkinMk B (StdHilbert B)
  let idx := K1.indexMap (φ := compactIncl B (StdHilbert B))
    (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
    compactIncl_injective calkinMk_surjective exact_compactIncl_calkinMk
  let eQ := K1.equivK1Unital (Calkin B (StdHilbert B))
  let mat1 : ∀ {R : Type v} [Ring R] [StarRing R], unitary R →* unitary (Mat 1 R) :=
    fun {R} _ _ =>
      { toFun := fun w => mat1Unitary w
        map_one' := Subtype.ext (Matrix.ext fun i j => by
          change (1 : R) = (1 : Mat 1 R) i j
          rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)])
        map_mul' := fun w₁ w₂ => Subtype.ext (Matrix.ext fun i j => by
          let M₁ : Mat 1 R := fun _ _ => w₁.1
          let M₂ : Mat 1 R := fun _ _ => w₂.1
          change w₁.1 * w₂.1 = (M₁ * M₂) i j
          rw [Matrix.mul_apply, Fin.sum_univ_one]) }
  let mkU (V : unitary (Adjointable B (StdHilbert B) (StdHilbert B))) :
      unitary (Calkin B (StdHilbert B)) :=
    ⟨π V.1, ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp V.2).1, map_one],
             by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp V.2).2, map_one]⟩⟩
  have hkill : ∀ V : unitary (Adjointable B (StdHilbert B) (StdHilbert B)),
      idx (eQ.symm (K1Unital.classOf (mat1 (mkU V)))) = 0 := by
    intro V
    let πU : Adjointable B (StdHilbert B) (StdHilbert B) →⋆ₐ[ℂ] Calkin B (StdHilbert B) :=
      { π.toNonUnitalAlgHom with
        map_one' := map_one π
        commutes' := fun c => by
          change π (c • (1 : Adjointable B (StdHilbert B) (StdHilbert B))) = c • 1
          rw [map_smul, map_one]
        map_star' := map_star π }
    have hmap : eQ.symm (K1Unital.classOf (mat1 (mkU V))) =
        K1.map πU.toNonUnitalStarAlgHom ((K1.equivK1Unital (Adjointable B (StdHilbert B) (StdHilbert B))).symm
          (K1Unital.classOf (mat1 V))) := by
      apply eQ.injective
      rw [eQ.apply_symm_apply, Suspension.equivK1Unital_map_of_unital πU,
        (K1.equivK1Unital (Adjointable B (StdHilbert B) (StdHilbert B))).apply_symm_apply,
        K1Unital.map_classOf]
      rfl
    rw [hmap]
    exact ((K1.exact_map_indexMap (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B)) (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))) _).mpr
      ⟨(K1.equivK1Unital (Adjointable B (StdHilbert B) (StdHilbert B))).symm (K1Unital.classOf (mat1 V)), rfl⟩
  dsimp only [fredholmIndexWith]
  refine congrArg (K0.compactEquiv B) ?_
  suffices h : ∀
      (hL' : S'.adj.comp S' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
      (hR' : S'.comp S'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
      (hL'' : S''.adj.comp S'' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
      (hR'' : S''.comp S''.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B)),
      idx (eQ.symm (K1Unital.classOf (mat1 (calkinUnitaryOfFredholm S' hL' hR')))) =
      idx (eQ.symm (K1Unital.classOf (mat1 (calkinUnitaryOfFredholm S'' hL'' hR'')))) from
    h _ _ _ _
  intro hL' hR' hL'' hR''
  have hu_eq : mat1 (calkinUnitaryOfFredholm S'' hL'' hR'') =
      mat1 (mkU V₁) * mat1 (calkinUnitaryOfFredholm S' hL' hR') * (mat1 (mkU V₀))⁻¹ := by
    apply Subtype.ext; refine Matrix.ext fun i j => ?_
    fin_cases i; fin_cases j
    change π S'' =
      ((mat1 (mkU V₁)).1 * (mat1 (calkinUnitaryOfFredholm S' hL' hR')).1 * star (mat1 (mkU V₀)).1) 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply]
    change π S'' = π V₁.1 * π S' * star (π V₀.1)
    have hmul : π (V₁.1 * S' * star V₀.1) = π V₁.1 * π S' * star (π V₀.1) := by
      rw [map_mul, map_mul, map_star]
    exact (congrArg π hrel).trans hmul
  symm
  rw [hu_eq, K1Unital.classOf_mul, K1Unital.classOf_mul, map_add, map_add]
  have hinv : idx (eQ.symm (K1Unital.classOf (mat1 (mkU V₀))⁻¹)) = 0 := by
    have h0 : K1Unital.classOf (mat1 (mkU V₀))⁻¹ = -K1Unital.classOf (mat1 (mkU V₀)) :=
      eq_neg_of_add_eq_zero_left (by rw [← K1Unital.classOf_mul, inv_mul_cancel, K1Unital.classOf_one])
    rw [h0, map_neg, map_neg, hkill V₀, neg_zero]
  rw [map_add, map_add, hkill V₁, hinv, zero_add, add_zero]

/-- The canonical stabilization-independent Fredholm index `fredholmIndex S ∈ K₀(B)`. -/
noncomputable def fredholmIndex {E₀ E₁ : Type v}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [SMul Bᵐᵒᵖ E₀] [CStarModule Bᵐᵒᵖ E₀]
    [CompleteSpace E₀] (hE₀ : CountablyGenerated B E₀)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [CompleteSpace E₁] (hE₁ : CountablyGenerated B E₁)
    (S : Adjointable B E₀ E₁)
    (hL : S.adj.comp S - Adjointable.id B E₀ ∈ compactClosedStarIdeal B E₀)
    (hR : S.comp S.adj - Adjointable.id B E₁ ∈ compactClosedStarIdeal B E₁) :
    K0 B :=
  fredholmIndexWith S hL hR
    ((kasparov_stabilization hE₀))
    ((kasparov_stabilization hE₁))

/-- Even and odd projections `p₀ = ½(P + Pγ)` and `p₁ = ½(P - Pγ)` associated to a Kasparov
`(ℂ, B)`-bimodule `E`, where `P = E.leftAct 1` and `γ = E.grading`. -/
noncomputable def evenProj (E : KasparovBimodule ℂ B) : Adjointable B E.carrier E.carrier :=
  (2 : ℂ)⁻¹ • (E.leftAct 1 + (E.leftAct 1).comp E.grading)

noncomputable def oddProj (E : KasparovBimodule ℂ B) : Adjointable B E.carrier E.carrier :=
  (2 : ℂ)⁻¹ • (E.leftAct 1 - (E.leftAct 1).comp E.grading)

omit [IsSigmaUnital B] in
lemma leftAct_one_isStarProjection (E : KasparovBimodule ℂ B) :
    IsStarProjection (E.leftAct 1) :=
  ⟨by change (E.leftAct 1).comp (E.leftAct 1) = E.leftAct 1
      change E.leftAct 1 * E.leftAct 1 = E.leftAct 1
      rw [← map_mul, mul_one],
   by change (E.leftAct 1).adj = E.leftAct 1
      change star (E.leftAct 1) = E.leftAct 1
      rw [← map_star, star_one]⟩

lemma evenProj_isStarProjection (E : KasparovBimodule ℂ B) :
    IsStarProjection (evenProj E) := by
  have hP := leftAct_one_isStarProjection E
  have hcomm : (E.leftAct 1).comp E.grading = E.grading.comp (E.leftAct 1) := E.leftAct_even 1
  have hγ2 : E.grading.comp E.grading = Adjointable.id B E.carrier := E.grading_sq
  constructor
  · change (evenProj E).comp (evenProj E) = evenProj E
    dsimp only [evenProj]
    rw [adj_smul_comp, adj_comp_smul, smul_smul]
    have hsq : (E.leftAct 1 + (E.leftAct 1).comp E.grading).comp
        (E.leftAct 1 + (E.leftAct 1).comp E.grading) =
        (2 : ℂ) • (E.leftAct 1 + (E.leftAct 1).comp E.grading) :=
      Adjointable.ext fun x => by
        have hP1 : ∀ y, E.leftAct 1 (E.leftAct 1 y) = E.leftAct 1 y :=
          fun y => congrArg (fun T => T y) (hP.isIdempotentElem.eq)
        have hc : ∀ y, E.leftAct 1 (E.grading y) = E.grading (E.leftAct 1 y) :=
          fun y => congrArg (fun T => T y) (hcomm)
        have hg : ∀ y, E.grading (E.grading y) = y :=
          fun y => congrArg (fun T => T y) (hγ2)
        change E.leftAct 1 (E.leftAct 1 x + E.leftAct 1 (E.grading x)) +
            E.leftAct 1 (E.grading (E.leftAct 1 x + E.leftAct 1 (E.grading x))) =
          (2 : ℂ) • (E.leftAct 1 x + E.leftAct 1 (E.grading x))
        rw [(E.leftAct 1).map_add, E.grading.map_add, (E.leftAct 1).map_add,
          hP1, hP1, hc (E.leftAct 1 x), hP1, ← hc x,
          hc (E.leftAct 1 (E.grading x)), hP1, ← hc (E.grading x), hg, two_smul]
        abel
    rw [hsq, smul_smul]; norm_num
  · change (evenProj E).adj = evenProj E
    dsimp only [evenProj]
    rw [Adjointable.adj_smul, Adjointable.adj_add, Adjointable.adj_comp,
      show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num,
      show (E.leftAct 1).adj = E.leftAct 1 from hP.isSelfAdjoint.star_eq, E.grading_adj, hcomm]

lemma oddProj_isStarProjection (E : KasparovBimodule ℂ B) :
    IsStarProjection (oddProj E) := by
  have hP := leftAct_one_isStarProjection E
  have hcomm : (E.leftAct 1).comp E.grading = E.grading.comp (E.leftAct 1) := E.leftAct_even 1
  have hγ2 : E.grading.comp E.grading = Adjointable.id B E.carrier := E.grading_sq
  constructor
  · change (oddProj E).comp (oddProj E) = oddProj E
    dsimp only [oddProj]
    rw [adj_smul_comp, adj_comp_smul, smul_smul]
    have hsq : (E.leftAct 1 - (E.leftAct 1).comp E.grading).comp
        (E.leftAct 1 - (E.leftAct 1).comp E.grading) =
        (2 : ℂ) • (E.leftAct 1 - (E.leftAct 1).comp E.grading) :=
      Adjointable.ext fun x => by
        have hP1 : ∀ y, E.leftAct 1 (E.leftAct 1 y) = E.leftAct 1 y :=
          fun y => congrArg (fun T => T y) (hP.isIdempotentElem.eq)
        have hc : ∀ y, E.leftAct 1 (E.grading y) = E.grading (E.leftAct 1 y) :=
          fun y => congrArg (fun T => T y) (hcomm)
        have hg : ∀ y, E.grading (E.grading y) = y :=
          fun y => congrArg (fun T => T y) (hγ2)
        change E.leftAct 1 (E.leftAct 1 x - E.leftAct 1 (E.grading x)) -
            E.leftAct 1 (E.grading (E.leftAct 1 x - E.leftAct 1 (E.grading x))) =
          (2 : ℂ) • (E.leftAct 1 x - E.leftAct 1 (E.grading x))
        rw [(E.leftAct 1).map_sub, E.grading.map_sub, (E.leftAct 1).map_sub,
          hP1, hP1, hc (E.leftAct 1 x), hP1, ← hc x,
          hc (E.leftAct 1 (E.grading x)), hP1, ← hc (E.grading x), hg, two_smul]
        abel
    rw [hsq, smul_smul]; norm_num
  · change (oddProj E).adj = oddProj E
    dsimp only [oddProj]
    rw [Adjointable.adj_smul, Adjointable.adj_sub, Adjointable.adj_comp,
      show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num,
      show (E.leftAct 1).adj = E.leftAct 1 from hP.isSelfAdjoint.star_eq, E.grading_adj, hcomm]

/-- Even and odd complemented Hilbert `B`-submodules of `φ(1) E`. -/
abbrev evenMod (E : KasparovBimodule ℂ B) : Type v :=
  RangeProj (evenProj E) (evenProj_isStarProjection E)

abbrev oddMod (E : KasparovBimodule ℂ B) : Type v :=
  RangeProj (oddProj E) (oddProj_isStarProjection E)

lemma evenMod_leftAct (E : KasparovBimodule ℂ B) (x : evenMod E) :
    E.leftAct 1 x.1 = x.1 := by
  have h := congrArg (E.leftAct 1) x.2
  have hP := leftAct_one_isStarProjection E
  have hP1 : ∀ y, E.leftAct 1 (E.leftAct 1 y) = E.leftAct 1 y :=
    fun y => congrArg (fun T => T y) (hP.isIdempotentElem.eq)
  have hlhs : E.leftAct 1 (evenProj E x.1) = evenProj E x.1 := by
    change E.leftAct 1 ((2 : ℂ)⁻¹ • (E.leftAct 1 x.1 + E.leftAct 1 (E.grading x.1))) = _
    rw [(E.leftAct 1).map_smul, (E.leftAct 1).map_add, hP1, hP1]; rfl
  rw [hlhs] at h; exact h.symm.trans x.2

lemma evenMod_grading (E : KasparovBimodule ℂ B) (x : evenMod E) :
    E.grading x.1 = x.1 := by
  have h := congrArg E.grading x.2
  have hcomm : ∀ y, E.leftAct 1 (E.grading y) = E.grading (E.leftAct 1 y) :=
    fun y => congrArg (fun T => T y) ((E.leftAct_even 1))
  have hg : ∀ y, E.grading (E.grading y) = y :=
    fun y => congrArg (fun T => T y) (E.grading_sq)
  have hlhs : E.grading (evenProj E x.1) = evenProj E x.1 := by
    change E.grading ((2 : ℂ)⁻¹ • (E.leftAct 1 x.1 + E.leftAct 1 (E.grading x.1))) = _
    rw [E.grading.map_smul, E.grading.map_add, ← hcomm, ← hcomm, hg, add_comm]; rfl
  rw [hlhs] at h; exact h.symm.trans x.2

lemma oddMod_leftAct (E : KasparovBimodule ℂ B) (x : oddMod E) :
    E.leftAct 1 x.1 = x.1 := by
  have h := congrArg (E.leftAct 1) x.2
  have hP := leftAct_one_isStarProjection E
  have hP1 : ∀ y, E.leftAct 1 (E.leftAct 1 y) = E.leftAct 1 y :=
    fun y => congrArg (fun T => T y) (hP.isIdempotentElem.eq)
  have hlhs : E.leftAct 1 (oddProj E x.1) = oddProj E x.1 := by
    change E.leftAct 1 ((2 : ℂ)⁻¹ • (E.leftAct 1 x.1 - E.leftAct 1 (E.grading x.1))) = _
    rw [(E.leftAct 1).map_smul, (E.leftAct 1).map_sub, hP1, hP1]; rfl
  rw [hlhs] at h; exact h.symm.trans x.2

lemma oddMod_grading (E : KasparovBimodule ℂ B) (x : oddMod E) :
    E.grading x.1 = -x.1 := by
  have h := congrArg E.grading x.2
  have hcomm : ∀ y, E.leftAct 1 (E.grading y) = E.grading (E.leftAct 1 y) :=
    fun y => congrArg (fun T => T y) ((E.leftAct_even 1))
  have hg : ∀ y, E.grading (E.grading y) = y :=
    fun y => congrArg (fun T => T y) (E.grading_sq)
  have hlhs : E.grading (oddProj E x.1) = -oddProj E x.1 := by
    change E.grading ((2 : ℂ)⁻¹ • (E.leftAct 1 x.1 - E.leftAct 1 (E.grading x.1))) = _
    rw [E.grading.map_smul, E.grading.map_sub, ← hcomm, ← hcomm, hg]
    change (2 : ℂ)⁻¹ • _ = -((2 : ℂ)⁻¹ • (E.leftAct 1 x.1 - E.leftAct 1 (E.grading x.1)))
    rw [← smul_neg]; congr 1; abel
  rw [hlhs] at h; exact h.symm.trans (congrArg Neg.neg x.2)

/-- Symmetrized odd operator `F_sa = ½(F + F*)` on `E`. -/
noncomputable def symmOp (E : KasparovBimodule ℂ B) : Adjointable B E.carrier E.carrier :=
  (2 : ℂ)⁻¹ • (E.op + E.op.adj)

omit [IsSigmaUnital B] in
lemma symmOp_adj (E : KasparovBimodule ℂ B) : (symmOp E).adj = symmOp E := by
  dsimp only [symmOp]
  rw [Adjointable.adj_smul, Adjointable.adj_add, Adjointable.adj_adj,
    show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, add_comm]

omit [IsSigmaUnital B] in
lemma symmOp_odd (E : KasparovBimodule ℂ B) :
    (symmOp E).comp E.grading = -E.grading.comp (symmOp E) := by
  have hodd_adj : E.op.adj.comp E.grading = -E.grading.comp E.op.adj := by
    have h := congrArg Adjointable.adj E.op_odd
    rw [Adjointable.adj_comp, Adjointable.adj_neg, Adjointable.adj_comp, E.grading_adj] at h
    calc E.op.adj.comp E.grading
        = -(-E.op.adj.comp E.grading) := (neg_neg _).symm
      _ = -E.grading.comp E.op.adj := by rw [← h]
  dsimp only [symmOp]
  rw [adj_smul_comp, adj_comp_smul, ← smul_neg]
  congr 1
  exact Adjointable.ext fun x => by
    have h1 := congrArg (fun T => T x) E.op_odd
    have h2 := congrArg (fun T => T x) hodd_adj
    change E.op (E.grading x) + E.op.adj (E.grading x) = -E.grading (E.op x + E.op.adj x)
    rw [E.grading.map_add, show E.op (E.grading x) = -E.grading (E.op x) from h1,
        show E.op.adj (E.grading x) = -E.grading (E.op.adj x) from h2]
    abel

omit [IsSigmaUnital B] in
lemma symmOp_sub_op_left_compact (E : KasparovBimodule ℂ B) :
    (E.leftAct 1).comp (symmOp E - E.op) ∈ compactClosedStarIdeal B E.carrier := by
  have heq : (E.leftAct 1).comp (symmOp E - E.op) =
      (-(2 : ℂ)⁻¹) • ((E.leftAct 1).comp (E.op - E.op.adj)) :=
    Adjointable.ext fun x => by
      change E.leftAct 1 ((2 : ℂ)⁻¹ • (E.op x + E.op.adj x) - E.op x) =
        (-(2 : ℂ)⁻¹) • E.leftAct 1 (E.op x - E.op.adj x)
      rw [(E.leftAct 1).map_sub, (E.leftAct 1).map_smul, (E.leftAct 1).map_add, (E.leftAct 1).map_sub]
      module
  rw [heq]; exact (compactClosedStarIdeal _ _).smul_mem _ (E.selfAdj_compact 1)

omit [IsSigmaUnital B] in
lemma symmOp_comm_compact (E : KasparovBimodule ℂ B) :
    (symmOp E).comp (E.leftAct 1) - (E.leftAct 1).comp (symmOp E) ∈
      compactClosedStarIdeal B E.carrier := by
  have hP := leftAct_one_isStarProjection E
  have hstar : E.op.adj.comp (E.leftAct 1) - (E.leftAct 1).comp E.op.adj ∈
      compactClosedStarIdeal B E.carrier := by
    have h := (compactClosedStarIdeal _ _).star_mem _ (E.comm_compact 1)
    change (E.op.comp (E.leftAct 1) - (E.leftAct 1).comp E.op).adj ∈ _ at h
    rw [Adjointable.adj_sub, Adjointable.adj_comp, Adjointable.adj_comp, (show (E.leftAct 1).adj = E.leftAct 1 from hP.isSelfAdjoint.star_eq)] at h
    simpa only [neg_sub] using (compactClosedStarIdeal _ _).neg_mem h
  have heq : (symmOp E).comp (E.leftAct 1) - (E.leftAct 1).comp (symmOp E) =
      (2 : ℂ)⁻¹ • ((E.op.comp (E.leftAct 1) - (E.leftAct 1).comp E.op) +
                   (E.op.adj.comp (E.leftAct 1) - (E.leftAct 1).comp E.op.adj)) :=
    Adjointable.ext fun x => by
      change (2 : ℂ)⁻¹ • (E.op (E.leftAct 1 x) + E.op.adj (E.leftAct 1 x)) -
          E.leftAct 1 ((2 : ℂ)⁻¹ • (E.op x + E.op.adj x)) =
        (2 : ℂ)⁻¹ • ((E.op (E.leftAct 1 x) - E.leftAct 1 (E.op x)) +
          (E.op.adj (E.leftAct 1 x) - E.leftAct 1 (E.op.adj x)))
      rw [(E.leftAct 1).map_smul, (E.leftAct 1).map_add]
      module
  rw [heq]
  exact (compactClosedStarIdeal _ _).smul_mem _
    ((compactClosedStarIdeal _ _).add_mem (E.comm_compact 1) hstar)

lemma symmOp_sq_sub_one_left_compact (E : KasparovBimodule ℂ B) :
    (E.leftAct 1).comp ((symmOp E).comp (symmOp E) - Adjointable.id B E.carrier) ∈
      compactClosedStarIdeal B E.carrier := by
  have h1 := symmOp_sub_op_left_compact E
  have h2 := E.sq_sub_one_compact 1
  have h3 := E.comm_compact 1
  have hdecomp : (E.leftAct 1).comp ((symmOp E).comp (symmOp E) - Adjointable.id B E.carrier) =
      ((E.leftAct 1).comp (symmOp E - E.op)).comp (symmOp E) +
      ((E.leftAct 1).comp E.op - E.op.comp (E.leftAct 1)).comp (symmOp E - E.op) +
      E.op.comp ((E.leftAct 1).comp (symmOp E - E.op)) +
      (E.leftAct 1).comp (E.op.comp E.op - Adjointable.id B E.carrier) :=
    Adjointable.ext fun x => by
      change E.leftAct 1 (symmOp E (symmOp E x) - x) =
        E.leftAct 1 (symmOp E (symmOp E x) - E.op (symmOp E x)) +
        (E.leftAct 1 (E.op (symmOp E x - E.op x)) - E.op (E.leftAct 1 (symmOp E x - E.op x))) +
        E.op (E.leftAct 1 (symmOp E x - E.op x)) +
        E.leftAct 1 (E.op (E.op x) - x)
      simp only [(E.leftAct 1).map_sub, E.op.map_sub]
      abel
  rw [hdecomp]
  have hc : (E.leftAct 1).comp E.op - E.op.comp (E.leftAct 1) ∈ compactClosedStarIdeal B E.carrier := by
    simpa only [neg_sub] using (compactClosedStarIdeal _ _).neg_mem h3
  exact (compactClosedStarIdeal _ _).add_mem
    ((compactClosedStarIdeal _ _).add_mem
      ((compactClosedStarIdeal _ _).add_mem
        ((compactClosedStarIdeal _ _).mul_mem_right h1 _)
        ((compactClosedStarIdeal _ _).mul_mem_right hc _))
      ((compactClosedStarIdeal _ _).mul_mem_left _ h1))
    h2

/-- The Fredholm operator `S = incl₁* ∘ F_sa ∘ incl₀ : evenMod E → oddMod E`. -/
noncomputable def fredholmOp (E : KasparovBimodule ℂ B) :
    Adjointable B (evenMod E) (oddMod E) :=
  (RangeProj.incl (oddProj E) (oddProj_isStarProjection E)).adj.comp
    ((symmOp E).comp (RangeProj.incl (evenProj E) (evenProj_isStarProjection E)))

lemma fredholmOp_left_compact (E : KasparovBimodule ℂ B) :
    (fredholmOp E).adj.comp (fredholmOp E) - Adjointable.id B (evenMod E) ∈
      compactClosedStarIdeal B (evenMod E) := by
  let j₀ := RangeProj.incl (evenProj E) (evenProj_isStarProjection E)
  let j₁ := RangeProj.incl (oddProj E) (oddProj_isStarProjection E)
  let P := E.leftAct 1
  let F := symmOp E
  have hodd_F : ∀ x : evenMod E, oddProj E (F x.1) = P (F x.1) := fun x => by
    have h1 : E.grading (F x.1) = -F (E.grading x.1) :=
      neg_eq_iff_eq_neg.mp (congrArg (fun T => T x.1) (symmOp_odd E)).symm
    have h2 : E.grading x.1 = x.1 := evenMod_grading E x
    calc oddProj E (F x.1)
        = (2 : ℂ)⁻¹ • (P (F x.1) - P (E.grading (F x.1))) := rfl
      _ = (2 : ℂ)⁻¹ • (P (F x.1) - P (-F x.1)) := by rw [h1, h2]
      _ = (2 : ℂ)⁻¹ • (P (F x.1) + P (F x.1)) := by rw [P.map_neg, sub_neg_eq_add]
      _ = P (F x.1) := by rw [← two_smul ℂ, smul_smul]; norm_num
  have hK : F.comp (P.comp F - F.comp P) + (F.comp F - Adjointable.id B E.carrier).comp P ∈
      compactClosedStarIdeal B E.carrier := by
    have hc : P.comp F - F.comp P ∈ compactClosedStarIdeal B E.carrier := by
      simpa only [neg_sub] using (compactClosedStarIdeal _ _).neg_mem (symmOp_comm_compact E)
    have hsq : (F.comp F - Adjointable.id B E.carrier).comp P ∈ compactClosedStarIdeal B E.carrier := by
      have h := (compactClosedStarIdeal _ _).star_mem _ (symmOp_sq_sub_one_left_compact E)
      change (P.comp (F.comp F - Adjointable.id B E.carrier)).adj ∈ _ at h
      have hP := leftAct_one_isStarProjection E
      rw [Adjointable.adj_comp, Adjointable.adj_sub, Adjointable.adj_comp, Adjointable.adj_id,
        symmOp_adj, (show (E.leftAct 1).adj = E.leftAct 1 from hP.isSelfAdjoint.star_eq)] at h
      exact h
    exact (compactClosedStarIdeal _ _).add_mem
      ((compactClosedStarIdeal _ _).mul_mem_left _ hc) hsq
  have heq : (fredholmOp E).adj.comp (fredholmOp E) - Adjointable.id B (evenMod E) =
      j₀.adj.comp ((F.comp (P.comp F - F.comp P) + (F.comp F - Adjointable.id B E.carrier).comp P).comp j₀) :=
    Adjointable.ext fun x => RangeProj.ext (by
      have hPx : P x.1 = x.1 := evenMod_leftAct E x
      have hev : evenProj E (F (oddProj E (F x.1))) - x.1 =
          evenProj E (F (P (F x.1)) - F (F (P x.1)) + (F (F (P x.1)) - P x.1)) := by
        have hx : x.1 = evenProj E x.1 := x.2.symm
        calc evenProj E (F (oddProj E (F x.1))) - x.1
            = evenProj E (F (P (F x.1))) - evenProj E (P x.1) := by rw [hodd_F x, hPx, ← hx]
          _ = evenProj E (F (P (F x.1)) - P x.1) := ((evenProj E).map_sub _ _).symm
          _ = evenProj E (F (P (F x.1)) - F (F (P x.1)) + (F (F (P x.1)) - P x.1)) := by
                congr 1; abel
      simp only [fredholmOp, j₀, j₁, RangeProj.incl, Adjointable.sub_apply, Adjointable.comp_apply,
        Adjointable.add_apply, Adjointable.id_apply, Adjointable.adj_apply, Adjointable.adj_comp,
        Adjointable.adj_adj, symmOp_adj]
      change evenProj E (F (oddProj E (F x.1))) - x.1 =
        evenProj E (F (P (F x.1) - F (P x.1)) + (F (F (P x.1)) - P x.1))
      exact hev.trans (congrArg (evenProj E) (by rw [F.map_sub])))
  rw [heq]; exact comp_compact_comp_r _ _ hK

lemma fredholmOp_right_compact (E : KasparovBimodule ℂ B) :
    (fredholmOp E).comp (fredholmOp E).adj - Adjointable.id B (oddMod E) ∈
      compactClosedStarIdeal B (oddMod E) := by
  let j₀ := RangeProj.incl (evenProj E) (evenProj_isStarProjection E)
  let j₁ := RangeProj.incl (oddProj E) (oddProj_isStarProjection E)
  let P := E.leftAct 1
  let F := symmOp E
  have hev_F : ∀ x : oddMod E, evenProj E (F x.1) = P (F x.1) := fun x => by
    have h1 : E.grading (F x.1) = -F (E.grading x.1) :=
      neg_eq_iff_eq_neg.mp (congrArg (fun T => T x.1) (symmOp_odd E)).symm
    have h2 : E.grading x.1 = -x.1 := oddMod_grading E x
    calc evenProj E (F x.1)
        = (2 : ℂ)⁻¹ • (P (F x.1) + P (E.grading (F x.1))) := rfl
      _ = (2 : ℂ)⁻¹ • (P (F x.1) + P (-F (-x.1))) := by rw [h1, h2]
      _ = (2 : ℂ)⁻¹ • (P (F x.1) + P (F x.1)) := by rw [F.map_neg, neg_neg]
      _ = P (F x.1) := by rw [← two_smul ℂ, smul_smul]; norm_num
  have hK : F.comp (P.comp F - F.comp P) + (F.comp F - Adjointable.id B E.carrier).comp P ∈
      compactClosedStarIdeal B E.carrier := by
    have hc : P.comp F - F.comp P ∈ compactClosedStarIdeal B E.carrier := by
      simpa only [neg_sub] using (compactClosedStarIdeal _ _).neg_mem (symmOp_comm_compact E)
    have hsq : (F.comp F - Adjointable.id B E.carrier).comp P ∈ compactClosedStarIdeal B E.carrier := by
      have h := (compactClosedStarIdeal _ _).star_mem _ (symmOp_sq_sub_one_left_compact E)
      change (P.comp (F.comp F - Adjointable.id B E.carrier)).adj ∈ _ at h
      have hP := leftAct_one_isStarProjection E
      rw [Adjointable.adj_comp, Adjointable.adj_sub, Adjointable.adj_comp, Adjointable.adj_id,
        symmOp_adj, (show (E.leftAct 1).adj = E.leftAct 1 from hP.isSelfAdjoint.star_eq)] at h
      exact h
    exact (compactClosedStarIdeal _ _).add_mem
      ((compactClosedStarIdeal _ _).mul_mem_left _ hc) hsq
  have heq : (fredholmOp E).comp (fredholmOp E).adj - Adjointable.id B (oddMod E) =
      j₁.adj.comp ((F.comp (P.comp F - F.comp P) + (F.comp F - Adjointable.id B E.carrier).comp P).comp j₁) :=
    Adjointable.ext fun x => RangeProj.ext (by
      have hPx : P x.1 = x.1 := oddMod_leftAct E x
      have hFadj : (fredholmOp E).adj = j₀.adj.comp (F.comp j₁) := by
        dsimp only [fredholmOp]
        rw [Adjointable.adj_comp, Adjointable.adj_comp, Adjointable.adj_adj, symmOp_adj]
        exact Adjointable.ext fun _ => rfl
      have hev : oddProj E (F (evenProj E (F x.1))) - x.1 =
          oddProj E (F (P (F x.1)) - F (F (P x.1)) + (F (F (P x.1)) - P x.1)) := by
        have hx : x.1 = oddProj E x.1 := x.2.symm
        calc oddProj E (F (evenProj E (F x.1))) - x.1
            = oddProj E (F (P (F x.1))) - oddProj E (P x.1) := by rw [hev_F x, hPx, ← hx]
          _ = oddProj E (F (P (F x.1)) - P x.1) := ((oddProj E).map_sub _ _).symm
          _ = oddProj E (F (P (F x.1)) - F (F (P x.1)) + (F (F (P x.1)) - P x.1)) := by
                congr 1; abel
      simp only [fredholmOp, j₀, j₁, RangeProj.incl, Adjointable.sub_apply, Adjointable.comp_apply,
        Adjointable.add_apply, Adjointable.id_apply, Adjointable.adj_apply, Adjointable.adj_comp,
        Adjointable.adj_adj, symmOp_adj]
      change oddProj E (F (evenProj E (F x.1))) - x.1 =
        oddProj E (F (P (F x.1) - F (P x.1)) + (F (F (P x.1)) - P x.1))
      exact hev.trans (congrArg (oddProj E) (by rw [F.map_sub])))
  rw [heq]; exact comp_compact_comp_r _ _ hK

/-- Raw `K₀(B)`-valued Fredholm index of a Kasparov `(ℂ, B)`-bimodule. -/
noncomputable def toK0Raw (E : KasparovBimodule ℂ B) : K0 B :=
  fredholmIndex
    (RangeProj.countablyGenerated E.countablyGenerated)
    (RangeProj.countablyGenerated E.countablyGenerated)
    (fredholmOp E)
    (fredholmOp_left_compact E)
    (fredholmOp_right_compact E)

lemma toK0Raw_eq_of_unitaryEquiv {E₁ E₂ : KasparovBimodule ℂ B}
    (h : KasparovBimodule.UnitaryEquiv E₁ E₂) :
    toK0Raw E₁ = toK0Raw E₂ := by
  obtain ⟨U, hγ, hφ, hF⟩ := h
  have hP1 : ∀ x, U (E₁.leftAct 1 x) = E₂.leftAct 1 (U x) :=
    fun x => congrArg (fun T => T x) ((hφ 1))
  have hγ1 : ∀ x, U (E₁.grading x) = E₂.grading (U x) :=
    fun x => congrArg (fun T => T x) (hγ)
  have hF1 : ∀ x, U (E₁.op x) = E₂.op (U x) :=
    fun x => congrArg (fun T => T x) (hF)
  have hFa : ∀ x, U (symmOp E₁ x) = symmOp E₂ (U x) := fun x => by
    have hFadj : ∀ y, U (E₁.op.adj y) = E₂.op.adj (U y) := fun y => by
      have hh := congrArg Adjointable.adj hF
      rw [Adjointable.adj_comp, Adjointable.adj_comp] at hh
      have hy := congrArg (fun T => T (U y)) hh
      change E₁.op.adj (U.symm (U y)) = U.symm (E₂.op.adj (U y)) at hy
      rw [show U.symm (U y) = y from U.left_inv y] at hy
      exact (congrArg U hy).trans (U.right_inv _)
    change U ((2 : ℂ)⁻¹ • (E₁.op x + E₁.op.adj x)) = (2 : ℂ)⁻¹ • (E₂.op (U x) + E₂.op.adj (U x))
    rw [U.toAdjointable.map_smul, U.toAdjointable.map_add, hF1, hFadj]
  have hev : ∀ x, U (evenProj E₁ x) = evenProj E₂ (U x) := fun x => by
    change U ((2 : ℂ)⁻¹ • (E₁.leftAct 1 x + E₁.leftAct 1 (E₁.grading x))) =
      (2 : ℂ)⁻¹ • (E₂.leftAct 1 (U x) + E₂.leftAct 1 (E₂.grading (U x)))
    rw [U.toAdjointable.map_smul, U.toAdjointable.map_add, hP1, hP1, hγ1]
  have hod : ∀ x, U (oddProj E₁ x) = oddProj E₂ (U x) := fun x => by
    change U ((2 : ℂ)⁻¹ • (E₁.leftAct 1 x - E₁.leftAct 1 (E₁.grading x))) =
      (2 : ℂ)⁻¹ • (E₂.leftAct 1 (U x) - E₂.leftAct 1 (E₂.grading (U x)))
    rw [U.toAdjointable.map_smul, U.toAdjointable.map_sub, hP1, hP1, hγ1]
  let U₀ : AdjointableEquiv B (evenMod E₁) (evenMod E₂) :=
    { toAdjointable :=
        { toFun := fun x => ⟨U x.1, by rw [← hev, x.2]⟩
          adjointFun := fun y => ⟨U.symm y.1, by
            have h := congrArg U.symm (by rw [hev, U.right_inv, y.2] : U (evenProj E₁ (U.symm y.1)) = U (U.symm y.1))
            simpa only [U.left_inv] using h⟩
          inner_map_left := fun x y => by
            show innerR B (U x.1) y.1 = innerR B x.1 (U.symm y.1)
            exact U.toAdjointable.inner_map_left x.1 y.1 }
      adj_comp_self := Adjointable.ext fun x => RangeProj.ext (U.left_inv x.1)
      self_comp_adj := Adjointable.ext fun y => RangeProj.ext (U.right_inv y.1) }
  let U₁ : AdjointableEquiv B (oddMod E₁) (oddMod E₂) :=
    { toAdjointable :=
        { toFun := fun x => ⟨U x.1, by rw [← hod, x.2]⟩
          adjointFun := fun y => ⟨U.symm y.1, by
            have h := congrArg U.symm (by rw [hod, U.right_inv, y.2] : U (oddProj E₁ (U.symm y.1)) = U (U.symm y.1))
            simpa only [U.left_inv] using h⟩
          inner_map_left := fun x y => by
            show innerR B (U x.1) y.1 = innerR B x.1 (U.symm y.1)
            exact U.toAdjointable.inner_map_left x.1 y.1 }
      adj_comp_self := Adjointable.ext fun x => RangeProj.ext (U.left_inv x.1)
      self_comp_adj := Adjointable.ext fun y => RangeProj.ext (U.right_inv y.1) }
  let W₀ := (kasparov_stabilization (RangeProj.countablyGenerated (q := evenProj E₂) (hq := evenProj_isStarProjection E₂) E₂.countablyGenerated))
  let W₁ := (kasparov_stabilization (RangeProj.countablyGenerated (q := oddProj E₂) (hq := oddProj_isStarProjection E₂) E₂.countablyGenerated))
  let W₀' := (directSumMapEquiv U₀ (AdjointableEquiv.refl B (StdHilbert B))).trans W₀
  let W₁' := (directSumMapEquiv U₁ (AdjointableEquiv.refl B (StdHilbert B))).trans W₁
  have h1 : toK0Raw E₁ = fredholmIndexWith (fredholmOp E₁)
      (fredholmOp_left_compact E₁) (fredholmOp_right_compact E₁) W₀' W₁' :=
    fredholmIndexWith_indep _ _ _ _ W₀' _ W₁'
  have h2 : toK0Raw E₂ = fredholmIndexWith (fredholmOp E₂)
      (fredholmOp_left_compact E₂) (fredholmOp_right_compact E₂) W₀ W₁ :=
    fredholmIndexWith_indep _ _ _ _ W₀ _ W₁
  rw [h1, h2]
  dsimp only [fredholmIndexWith]
  have hSeq : W₁'.toAdjointable.comp ((diagOp (fredholmOp E₁) (Adjointable.id B (StdHilbert B))).comp W₀'.symm.toAdjointable) =
      W₁.toAdjointable.comp ((diagOp (fredholmOp E₂) (Adjointable.id B (StdHilbert B))).comp W₀.symm.toAdjointable) :=
    Adjointable.ext fun x => by
      dsimp only [W₀', W₁', AdjointableEquiv.trans, AdjointableEquiv.symm, directSumMapEquiv, AdjointableEquiv.refl]
      refine congrArg W₁.toAdjointable ((WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext ?_ ?_))
      · simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
          add_zero, zero_add, Equiv.apply_symm_apply]
        refine RangeProj.ext ?_
        change U (oddProj E₁ (symmOp E₁ (U.symm (WithCStarModule.equiv Bᵐᵒᵖ _ (W₀.symm x)).1.1))) =
          oddProj E₂ (symmOp E₂ (WithCStarModule.equiv Bᵐᵒᵖ _ (W₀.symm x)).1.1)
        rw [hod, hFa, U.right_inv]
      · simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
          add_zero, zero_add, Equiv.apply_symm_apply]; rfl
  refine congrArg (K0.compactEquiv B) (congrArg _ (congrArg (K1.equivK1Unital (Calkin B (StdHilbert B))).symm
    (congrArg K1Unital.classOf (Subtype.ext (Matrix.ext fun i j => ?_)))))
  exact congrArg (calkinMk B (StdHilbert B)) hSeq

/-! ### Block operators, compact stability naturality, and `KK.toK0` -/

/-- The `2×2` block operator `[[A, B], [C, D]]` on `E₁ ⊕ E₂`. -/
def blockOp2 {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (a : Adjointable B E₁ E₁) (b : Adjointable B E₂ E₁)
    (c : Adjointable B E₁ E₂) (d : Adjointable B E₂ E₂) :
    Adjointable B (DirectSumMod B E₁ E₂) (DirectSumMod B E₁ E₂) where
  toFun p :=
    let xy := WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).symm (a xy.1 + b xy.2, c xy.1 + d xy.2)
  adjointFun p :=
    let xy := WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).symm (a.adj xy.1 + c.adj xy.2, b.adj xy.1 + d.adj xy.2)
  inner_map_left p q := by
    let x := WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p
    let y := WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) q
    change innerR B (a x.1 + b x.2) y.1 + innerR B (c x.1 + d x.2) y.2 =
      innerR B x.1 (a.adj y.1 + c.adj y.2) + innerR B x.2 (b.adj y.1 + d.adj y.2)
    simp only [innerR_add_left, innerR_add_right]
    change innerR B (a x.1) y.1 + innerR B (b x.2) y.1 +
        (innerR B (c x.1) y.2 + innerR B (d x.2) y.2) =
      innerR B x.1 (a.adjointFun y.1) + innerR B x.1 (c.adjointFun y.2) +
        (innerR B x.2 (b.adjointFun y.1) + innerR B x.2 (d.adjointFun y.2))
    rw [a.inner_map_left, b.inner_map_left, c.inner_map_left, d.inner_map_left]
    abel

@[simp]
private lemma blockOp2_fst {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (a : Adjointable B E₁ E₁) (b : Adjointable B E₂ E₁)
    (c : Adjointable B E₁ E₂) (d : Adjointable B E₂ E₂)
    (p : DirectSumMod B E₁ E₂) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) (blockOp2 a b c d p)).1 =
      a (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).1 + b (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).2 := by
  simp [blockOp2]

@[simp]
private lemma blockOp2_snd {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (a : Adjointable B E₁ E₁) (b : Adjointable B E₂ E₁)
    (c : Adjointable B E₁ E₂) (d : Adjointable B E₂ E₂)
    (p : DirectSumMod B E₁ E₂) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) (blockOp2 a b c d p)).2 =
      c (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).1 + d (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).2 := by
  simp [blockOp2]

@[simp]
private lemma blockOp2_fst_val {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (a : Adjointable B E₁ E₁) (b : Adjointable B E₂ E₁)
    (c : Adjointable B E₁ E₂) (d : Adjointable B E₂ E₂)
    (p : DirectSumMod B E₁ E₂) :
    ((blockOp2 a b c d).toFun p).1 = a p.1 + b p.2 := by
  simp [blockOp2]

@[simp]
private lemma blockOp2_snd_val {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (a : Adjointable B E₁ E₁) (b : Adjointable B E₂ E₁)
    (c : Adjointable B E₁ E₂) (d : Adjointable B E₂ E₂)
    (p : DirectSumMod B E₁ E₂) :
    ((blockOp2 a b c d).toFun p).2 = c p.1 + d p.2 := by
  simp [blockOp2]

/-- Canonical embedding `K ↦ diagOp K 0` on `𝒦_B(E) →⋆ₙₐ 𝒦_B(E ⊕ E)`. -/
def compactDiagInl (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] :
    CompactOps B E →⋆ₙₐ[ℂ] CompactOps B (DirectSumMod B E E) where
  toFun K := ⟨diagOp K.1 0, diagOp_mem_compact K.2 (compactClosedStarIdeal _ _).zero_mem⟩
  map_smul' c K := Subtype.ext <| by
    change diagOp (c • K.1) 0 = c • diagOp K.1 0
    exact Adjointable.ext fun p =>
      (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
        (by simp [diagOp, blockOp])
        (by simp [diagOp, blockOp]))
  map_zero' := Subtype.ext diagOp_zero
  map_add' K₁ K₂ := Subtype.ext <| by
    change diagOp (K₁.1 + K₂.1) 0 = diagOp K₁.1 0 + diagOp K₂.1 0
    rw [← diagOp_add, add_zero]
  map_mul' K₁ K₂ := Subtype.ext <| by
    change diagOp (K₁.1.comp K₂.1) 0 = (diagOp K₁.1 0).comp (diagOp K₂.1 0)
    rw [diagOp_comp]
    exact congrArg (diagOp (K₁.1.comp K₂.1)) (Adjointable.ext fun _ => rfl)
  map_star' K := Subtype.ext <| by
    change diagOp K.1.adj 0 = (diagOp K.1 0).adj
    rw [diagOp_adj]
    exact congrArg (diagOp K.1.adj) (Adjointable.ext fun _ => rfl)

/-- Canonical embedding `K ↦ diagOp 0 K` on `𝒦_B(E) →⋆ₙₐ 𝒦_B(E ⊕ E)`. -/
def compactDiagInr (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] :
    CompactOps B E →⋆ₙₐ[ℂ] CompactOps B (DirectSumMod B E E) where
  toFun K := ⟨diagOp 0 K.1, diagOp_mem_compact (compactClosedStarIdeal _ _).zero_mem K.2⟩
  map_smul' c K := Subtype.ext <| by
    change diagOp 0 (c • K.1) = c • diagOp 0 K.1
    exact Adjointable.ext fun p =>
      (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
        (by simp [diagOp, blockOp])
        (by simp [diagOp, blockOp]))
  map_zero' := Subtype.ext diagOp_zero
  map_add' K₁ K₂ := Subtype.ext <| by
    change diagOp 0 (K₁.1 + K₂.1) = diagOp 0 K₁.1 + diagOp 0 K₂.1
    rw [← diagOp_add, add_zero]
  map_mul' K₁ K₂ := Subtype.ext <| by
    change diagOp 0 (K₁.1.comp K₂.1) = (diagOp 0 K₁.1).comp (diagOp 0 K₂.1)
    rw [diagOp_comp]
    exact congrArg (fun T => diagOp T (K₁.1.comp K₂.1)) (Adjointable.ext fun _ => rfl)
  map_star' K := Subtype.ext <| by
    change diagOp 0 K.1.adj = (diagOp 0 K.1).adj
    rw [diagOp_adj]
    exact congrArg (fun T => diagOp T K.1.adj) (Adjointable.ext fun _ => rfl)

/-- Star-algebra isomorphism `Mat 2 (𝒦_B(E)) ≃⋆ₐ 𝒦_B(E ⊕ E)`. -/
noncomputable def mat2CompactEquiv (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] :
    Mat 2 (CompactOps B E) ≃⋆ₐ[ℂ] CompactOps B (DirectSumMod B E E) where
  toFun M := ⟨blockOp2 (M 0 0).1 (M 0 1).1 (M 1 0).1 (M 1 1).1, by
    let iL := inlOp B E E
    let iR := inrOp B E E
    have heq : blockOp2 (M 0 0).1 (M 0 1).1 (M 1 0).1 (M 1 1).1 =
        iL.comp ((M 0 0).1.comp iL.adj) +
        iL.comp ((M 0 1).1.comp iR.adj) +
        iR.comp ((M 1 0).1.comp iL.adj) +
        iR.comp ((M 1 1).1.comp iR.adj) :=
      Adjointable.ext fun p =>
        (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
          (by simp [blockOp2, iL, iR, inlOp, inrOp, Adjointable.adj_apply])
          (by simp [blockOp2, iL, iR, inlOp, inrOp, Adjointable.adj_apply]))
    rw [heq]
    exact (compactClosedStarIdeal _ _).add_mem
      ((compactClosedStarIdeal _ _).add_mem
        ((compactClosedStarIdeal _ _).add_mem
          (comp_compact_comp_r iL iL.adj (M 0 0).2)
          (comp_compact_comp_r iL iR.adj (M 0 1).2))
        (comp_compact_comp_r iR iL.adj (M 1 0).2))
      (comp_compact_comp_r iR iR.adj (M 1 1).2)⟩
  invFun K := fun i j =>
    let pi : Fin 2 → Adjointable B E (DirectSumMod B E E) := fun r =>
      if r = 0 then inlOp B E E else inrOp B E E
    ⟨(pi i).adj.comp (K.1.comp (pi j)), comp_compact_comp_r (pi i).adj (pi j) K.2⟩
  left_inv M := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      exact Subtype.ext (Adjointable.ext fun x => by simp [blockOp2, inlOp, inrOp])
  right_inv K := Subtype.ext (Adjointable.ext fun p => by
    apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    ext
    · change (K.1 (inlOp B E E p.fst)).fst + (K.1 (inrOp B E E p.snd)).fst = (K.1 p).fst
      have hp : p = inlOp B E E p.fst + inrOp B E E p.snd :=
        (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext (by simp [inlOp, inrOp]) (by simp [inlOp, inrOp]))
      conv_rhs => rw [hp, K.1.map_add]
      rfl
    · change (K.1 (inlOp B E E p.fst)).snd + (K.1 (inrOp B E E p.snd)).snd = (K.1 p).snd
      have hp : p = inlOp B E E p.fst + inrOp B E E p.snd :=
        (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext (by simp [inlOp, inrOp]) (by simp [inlOp, inrOp]))
      conv_rhs => rw [hp, K.1.map_add]
      rfl)
  map_mul' M N := Subtype.ext (Adjointable.ext fun p =>
    (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
      (by
        simp only [blockOp2_fst, blockOp2_snd, Matrix.mul_apply, Fin.sum_univ_two]
        change ((M 0 0).1 ((N 0 0).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1) +
              (M 0 1).1 ((N 1 0).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1)) +
            ((M 0 0).1 ((N 0 1).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2) +
              (M 0 1).1 ((N 1 1).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2)) =
          (M 0 0).1 ((N 0 0).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1 +
              (N 0 1).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2) +
            (M 0 1).1 ((N 1 0).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1 +
              (N 1 1).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2)
        rw [(M 0 0).1.map_add, (M 0 1).1.map_add]; abel)
      (by
        simp only [blockOp2_fst, blockOp2_snd, Matrix.mul_apply, Fin.sum_univ_two]
        change ((M 1 0).1 ((N 0 0).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1) +
              (M 1 1).1 ((N 1 0).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1)) +
            ((M 1 0).1 ((N 0 1).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2) +
              (M 1 1).1 ((N 1 1).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2)) =
          (M 1 0).1 ((N 0 0).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1 +
              (N 0 1).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2) +
            (M 1 1).1 ((N 1 0).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1 +
              (N 1 1).1 (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2)
        rw [(M 1 0).1.map_add, (M 1 1).1.map_add]; abel)))
  map_add' M N := Subtype.ext (Adjointable.ext fun p =>
    (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
      (by change ((M 0 0).1 p.fst + (N 0 0).1 p.fst) + ((M 0 1).1 p.snd + (N 0 1).1 p.snd) =
            ((M 0 0).1 p.fst + (M 0 1).1 p.snd) + ((N 0 0).1 p.fst + (N 0 1).1 p.snd); abel)
      (by change ((M 1 0).1 p.fst + (N 1 0).1 p.fst) + ((M 1 1).1 p.snd + (N 1 1).1 p.snd) =
            ((M 1 0).1 p.fst + (M 1 1).1 p.snd) + ((N 1 0).1 p.fst + (N 1 1).1 p.snd); abel)))
  map_smul' c M := Subtype.ext (Adjointable.ext fun p =>
    (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
      (by change c • (M 0 0).1 p.fst + c • (M 0 1).1 p.snd = c • ((M 0 0).1 p.fst + (M 0 1).1 p.snd)
          rw [smul_add])
      (by change c • (M 1 0).1 p.fst + c • (M 1 1).1 p.snd = c • ((M 1 0).1 p.fst + (M 1 1).1 p.snd)
          rw [smul_add])))
  map_star' M := Subtype.ext (Adjointable.ext fun p =>
    (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext rfl rfl))

lemma K0_map_compactDiagInl_injective (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] :
    Function.Injective (K0.map (compactDiagInl (B := B) E)) := by
  have heq : compactDiagInl (B := B) E =
      (mat2CompactEquiv (B := B) E).toNonUnitalStarAlgHom.comp
        (cornerHom (A := CompactOps B E) 2 (by norm_num)) :=
    NonUnitalStarAlgHom.ext fun K => Subtype.ext <| by
      change diagOp K.1 0 = blockOp2 K.1 0 0 0
      exact Adjointable.ext fun p =>
        (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
          (by simp [diagOp_fst_val, blockOp2_fst_val])
          (by simp [diagOp_snd_val, blockOp2_snd_val]))
  rw [heq, K0.map_comp]
  have h1 : Function.Injective (K0.map (mat2CompactEquiv (B := B) E).toNonUnitalStarAlgHom) := by
    intro x y hxy
    have := congrArg (K0.map (mat2CompactEquiv (B := B) E).symm.toNonUnitalStarAlgHom) hxy
    rw [← AddMonoidHom.comp_apply, ← K0.map_comp, ← AddMonoidHom.comp_apply, ← K0.map_comp] at this
    have hid : (mat2CompactEquiv (B := B) E).symm.toNonUnitalStarAlgHom.comp
        (mat2CompactEquiv (B := B) E).toNonUnitalStarAlgHom =
        NonUnitalStarAlgHom.id ℂ (Mat 2 (CompactOps B E)) :=
      NonUnitalStarAlgHom.ext fun M => (mat2CompactEquiv (B := B) E).symm_apply_apply M
    rw [hid, K0.map_id] at this
    exact this
  exact h1.comp (K0_map_cornerHom_bijective (B := CompactOps B E) 2 (by norm_num)).1

/-- Conjugation `𝒦_B(E) →⋆ₙₐ 𝒦_B(F)` induced by a unitary `U : E ≃ F`. -/
def compactConj {E F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    [CompleteSpace F]
    (U : AdjointableEquiv B E F) :
    CompactOps B E →⋆ₙₐ[ℂ] CompactOps B F where
  toFun K := ⟨U.toAdjointable.comp (K.1.comp U.symm.toAdjointable), comp_compact_comp_r _ _ K.2⟩
  map_smul' c K := Subtype.ext (Adjointable.ext fun x => U.toAdjointable.map_smul c (K.1 (U.symm x)))
  map_zero' := Subtype.ext (Adjointable.ext fun x => U.toAdjointable.map_zero)
  map_add' K₁ K₂ := Subtype.ext (Adjointable.ext fun x => U.toAdjointable.map_add _ _)
  map_mul' K₁ K₂ := Subtype.ext (Adjointable.ext fun x => by
    change U (K₁.1 (K₂.1 (U.symm x))) = U (K₁.1 (U.symm (U (K₂.1 (U.symm x)))))
    rw [U.left_inv])
  map_star' K := Subtype.ext (Adjointable.ext fun x => by
    change U (K.1.adj (U.symm x)) =
      (U.toAdjointable.comp (K.1.comp U.symm.toAdjointable)).adj x
    rw [Adjointable.adj_comp, Adjointable.adj_comp]; rfl)

/-- Homotopy of `compactDiagInl` and `compactDiagInr` on `𝒦_B(E)` via 2×2 rotation. -/
lemma K0_map_compactDiagInl_eq_inr (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] :
    K0.map (compactDiagInl (B := B) E) = K0.map (compactDiagInr (B := B) E) := by
  let rot (t : unitInterval) : AdjointableEquiv B (DirectSumMod B E E) (DirectSumMod B E E) :=
    let c : ℂ := Real.cos (Real.pi / 2 * (t : ℝ))
    let s : ℂ := Real.sin (Real.pi / 2 * (t : ℝ))
    let R := blockOp2 (c • Adjointable.id B E) ((-s) • Adjointable.id B E)
      (s • Adjointable.id B E) (c • Adjointable.id B E)
    have hcs : c * c + s * s = 1 := by
      have h := Real.cos_sq_add_sin_sq (Real.pi / 2 * (t : ℝ))
      have hc : (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) ^ 2 +
          (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) ^ 2 = 1 := by exact_mod_cast h
      simpa only [sq] using hc
    have hsc : star c = c ∧ star s = s :=
      ⟨Complex.conj_ofReal (Real.cos (Real.pi / 2 * (t : ℝ))),
       Complex.conj_ofReal (Real.sin (Real.pi / 2 * (t : ℝ)))⟩
    { toAdjointable := R
      adj_comp_self := Adjointable.ext fun p =>
        (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
          (by let xy := WithCStarModule.equiv Bᵐᵒᵖ (E × E) p
              change star c • (c • xy.1 + (-s) • xy.2) + star s • (s • xy.1 + c • xy.2) = xy.1
              rw [hsc.1, hsc.2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
              calc (c * c) • xy.1 + (c * -s) • xy.2 + ((s * s) • xy.1 + (s * c) • xy.2)
                  = (c * c + s * s) • xy.1 + (c * -s + s * c) • xy.2 := by rw [add_smul, add_smul]; abel
                _ = xy.1 := by rw [hcs, one_smul, show c * -s + s * c = 0 by ring, zero_smul, add_zero])
          (by let xy := WithCStarModule.equiv Bᵐᵒᵖ (E × E) p
              change star (-s) • (c • xy.1 + (-s) • xy.2) + star c • (s • xy.1 + c • xy.2) = xy.2
              rw [star_neg, hsc.1, hsc.2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
              calc (-s * c) • xy.1 + (-s * -s) • xy.2 + ((c * s) • xy.1 + (c * c) • xy.2)
                  = (-s * c + c * s) • xy.1 + (c * c + s * s) • xy.2 := by
                    rw [show -s * -s = s * s by ring, add_smul, add_smul]; abel
                _ = xy.2 := by rw [show -s * c + c * s = 0 by ring, zero_smul, zero_add, hcs, one_smul]))
      self_comp_adj := Adjointable.ext fun p =>
        (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
          (by let xy := WithCStarModule.equiv Bᵐᵒᵖ (E × E) p
              change c • (star c • xy.1 + star s • xy.2) + (-s) • (star (-s) • xy.1 + star c • xy.2) = xy.1
              rw [star_neg, hsc.1, hsc.2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
              calc (c * c) • xy.1 + (c * s) • xy.2 + ((-s * -s) • xy.1 + (-s * c) • xy.2)
                  = (c * c + s * s) • xy.1 + (c * s + -s * c) • xy.2 := by
                    rw [show -s * -s = s * s by ring, add_smul, add_smul]; abel
                _ = xy.1 := by rw [hcs, one_smul, show c * s + -s * c = 0 by ring, zero_smul, add_zero])
          (by let xy := WithCStarModule.equiv Bᵐᵒᵖ (E × E) p
              change s • (star c • xy.1 + star s • xy.2) + c • (star (-s) • xy.1 + star c • xy.2) = xy.2
              rw [star_neg, hsc.1, hsc.2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
              calc (s * c) • xy.1 + (s * s) • xy.2 + ((c * -s) • xy.1 + (c * c) • xy.2)
                  = (s * c + c * -s) • xy.1 + (c * c + s * s) • xy.2 := by rw [add_smul, add_smul]; abel
                _ = xy.2 := by rw [show s * c + c * -s = 0 by ring, zero_smul, zero_add, hcs, one_smul])) }
  let H : unitInterval → CompactOps B E →⋆ₙₐ[ℂ] CompactOps B (DirectSumMod B E E) :=
    fun t => (compactConj (rot t)).comp (compactDiagInl (B := B) E)
  refine K0.map_eq_of_homotopic
    ⟨H,
      NonUnitalStarAlgHom.ext fun K => Subtype.ext <| by
        change (rot 0).toAdjointable.comp ((diagOp K.1 0).comp (rot 0).symm.toAdjointable) = diagOp K.1 0
        have hR0 : (rot 0).toAdjointable = Adjointable.id B (DirectSumMod B E E) :=
          Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
            (by simp [rot, blockOp2_fst_val, Real.cos_zero, Real.sin_zero])
            (by simp [rot, blockOp2_snd_val, Real.cos_zero, Real.sin_zero]))
        have hR0s : (rot 0).symm.toAdjointable = Adjointable.id B (DirectSumMod B E E) := by
          change (rot 0).toAdjointable.adj = Adjointable.id B (DirectSumMod B E E)
          rw [hR0, Adjointable.adj_id]
        rw [hR0, hR0s]; exact Adjointable.ext fun _ => rfl,
      NonUnitalStarAlgHom.ext fun K => Subtype.ext <| by
        change (rot 1).toAdjointable.comp ((diagOp K.1 0).comp (rot 1).symm.toAdjointable) = diagOp 0 K.1
        let J : Adjointable B (DirectSumMod B E E) (DirectSumMod B E E) :=
          blockOp2 0 (-Adjointable.id B E) (Adjointable.id B E) 0
        have hR1 : (rot 1).toAdjointable = J :=
          Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
            (by simp [rot, J, blockOp2_fst_val, Real.cos_pi_div_two, Real.sin_pi_div_two])
            (by simp [rot, J, blockOp2_snd_val, Real.cos_pi_div_two, Real.sin_pi_div_two]))
        have hR1s : (rot 1).symm.toAdjointable = J.adj := by
          change (rot 1).toAdjointable.adj = J.adj; rw [hR1]
        rw [hR1, hR1s]
        exact Adjointable.ext fun p =>
          (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
            (by simp [J, blockOp2_fst_val, diagOp_snd_val])
            (by simp [J, blockOp2_snd_val, diagOp_fst_val, blockOp2, Adjointable.adj_apply])),
      fun K => by
        have hcc : Continuous fun t : unitInterval => (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) :=
          Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
        have hss : Continuous fun t : unitInterval => (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) :=
          Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
        have hRcont : Continuous fun t : unitInterval => (rot t).toAdjointable := by
          have : (fun t : unitInterval => (rot t).toAdjointable) = fun t : unitInterval =>
              (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) • Adjointable.id B (DirectSumMod B E E) +
              (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) •
                blockOp2 0 (-Adjointable.id B E) (Adjointable.id B E) 0 := by
            funext t; exact Adjointable.ext fun p =>
              (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).injective (Prod.ext
                (by simp [rot, blockOp2]) (by simp [rot, blockOp2, add_comm]))
          rw [this]
          exact (hcc.smul continuous_const).add (hss.smul continuous_const)
        have hOpCont : Continuous fun t : unitInterval =>
            (rot t).toAdjointable.comp ((diagOp K.1 0).comp (rot t).toAdjointable.adj) :=
          Adjointable.continuous_comp.comp
            (hRcont.prodMk (Adjointable.continuous_comp.comp
              (continuous_const.prodMk (Adjointable.continuous_adj.comp hRcont))))
        change Continuous fun t : unitInterval =>
          (⟨(rot t).toAdjointable.comp ((diagOp K.1 0).comp (rot t).toAdjointable.adj),
            comp_compact_comp_r _ _ (diagOp_mem_compact K.2 (compactClosedStarIdeal _ _).zero_mem)⟩ :
            CompactOps B (DirectSumMod B E E))
        exact hOpCont.subtype_mk _⟩

/-- Left multiplication by `b : B` on the right Hilbert `B`-module `Bᵐᵒᵖ`. -/
def leftMulOp (B : Type v) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (b : B) : Adjointable B Bᵐᵒᵖ Bᵐᵒᵖ where
  toFun x := MulOpposite.op (b * x.unop)
  adjointFun x := MulOpposite.op (star b * x.unop)
  inner_map_left x y := by
    change star (b * x.unop) * y.unop = star x.unop * (star b * y.unop)
    rw [star_mul, mul_assoc]

/-- The corner `*-`homomorphism `b ↦ j ∘ L_b ∘ j*` associated to any adjointable isometry
`j : Bᵐᵒᵖ → E`. -/
noncomputable def isoCorner {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E]
    (j : Adjointable B Bᵐᵒᵖ E) (hj : j.adj.comp j = Adjointable.id B Bᵐᵒᵖ) :
    B →⋆ₙₐ[ℂ] CompactOps B E :=
  let toOp (b : B) : Adjointable B E E := j.comp ((leftMulOp B b).comp j.adj)
  have hmem : ∀ b : B, toOp b ∈ compactClosedStarIdeal B E := fun b => by
    have ht : Filter.Tendsto
        (fun k : ℕ => rankOne (j (MulOpposite.op b))
          (j (MulOpposite.op (cfcₙ (fun r : ℝ => r / (r + ((k + 1 : ℕ) : ℝ)⁻¹)) (star b * b)))))
        Filter.atTop (nhds (toOp b)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
        (tendsto_rsmul_self_approx (B := B) (E := Bᵐᵒᵖ) (MulOpposite.op b)) ε hε
      refine ⟨N, fun k hk => ?_⟩
      let ek : B := cfcₙ (fun r : ℝ => r / (r + ((k + 1 : ℕ) : ℝ)⁻¹)) (star b * b)
      have hek_sa : star ek = ek :=
        (cfcₙ_nonneg (a := star b * b) (f := fun r : ℝ => r / (r + ((k + 1 : ℕ) : ℝ)⁻¹))
          fun t ht => div_nonneg
            (quasispectrum_nonneg_of_nonneg _ (star_mul_self_nonneg b) t ht)
            (by linarith [quasispectrum_nonneg_of_nonneg _ (star_mul_self_nonneg b) t ht,
              show (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ by positivity])).isSelfAdjoint.star_eq
      rw [dist_eq_norm]
      have hrk : rankOne (j (MulOpposite.op b)) (j (MulOpposite.op ek)) = toOp (b * ek) :=
        Adjointable.ext fun x => by
          change rsmul (j (MulOpposite.op b)) (innerR B (j (MulOpposite.op ek)) x) =
            j (MulOpposite.op (b * ek * (j.adj x).unop))
          rw [← j.map_rsmul]
          congr 1
          have hinner : innerR B (j (MulOpposite.op ek)) x = star ek * (j.adj x).unop := by
            rw [j.inner_map_left]; rfl
          rw [hinner]
          apply MulOpposite.unop_injective
          change b * (star ek * (j.adj x).unop) = b * ek * (j.adj x).unop
          rw [hek_sa, mul_assoc]
      rw [show rankOne (j (MulOpposite.op b)) (j (MulOpposite.op ek)) - toOp b = toOp (b * ek - b) by
        rw [hrk]; exact Adjointable.ext fun x => by
          rw [Adjointable.sub_apply]
          change j (MulOpposite.op (b * ek * (j.adj x).unop)) - j (MulOpposite.op (b * (j.adj x).unop)) =
            j (MulOpposite.op ((b * ek - b) * (j.adj x).unop))
          rw [← j.map_sub]; congr 1
          exact MulOpposite.unop_injective (sub_mul (b * ek) b (j.adj x).unop).symm]
      have hnj : ‖j‖ ≤ 1 := by
        have hsq : ‖j‖ ^ 2 ≤ 1 := by
          have h1 := Adjointable.norm_sq_le_norm_adj_comp_self j
          rw [hj] at h1
          exact h1.trans (Adjointable.norm_id_le_one (B := B) (E := Bᵐᵒᵖ))
        nlinarith [norm_nonneg j]
      have hnl : ‖leftMulOp B (b * ek - b)‖ ≤ ‖b * ek - b‖ :=
        (Adjointable.norm_le_iff (norm_nonneg _)).mpr fun y => by
          change ‖(b * ek - b) * y.unop‖ ≤ ‖b * ek - b‖ * ‖y.unop‖
          exact norm_mul_le _ _
      have hle : ‖toOp (b * ek - b)‖ ≤ ‖b * ek - b‖ := by
        calc ‖j.comp ((leftMulOp B (b * ek - b)).comp j.adj)‖
            ≤ ‖j‖ * (‖leftMulOp B (b * ek - b)‖ * ‖j.adj‖) :=
              (Adjointable.norm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (Adjointable.norm_comp_le _ _) (norm_nonneg _))
          _ = ‖j‖ * (‖leftMulOp B (b * ek - b)‖ * ‖j‖) := by rw [Adjointable.norm_adj]
          _ ≤ 1 * (‖b * ek - b‖ * 1) :=
              mul_le_mul hnj (mul_le_mul hnl hnj (norm_nonneg j) (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
          _ = ‖b * ek - b‖ := by ring
      have hek : ‖b * ek - b‖ < ε := by
        have h1 := hN k hk
        rw [dist_eq_norm, norm_sub_rev] at h1
        change ‖MulOpposite.op b - rsmul (MulOpposite.op b) ek‖ < ε at h1
        rw [show rsmul (MulOpposite.op b) ek = MulOpposite.op (b * ek) from rfl,
          ← MulOpposite.op_sub, MulOpposite.norm_op, norm_sub_rev] at h1
        exact h1
      exact hle.trans_lt hek
    exact (compactClosedStarIdeal B E).isClosed.mem_of_tendsto ht
      (Filter.Eventually.of_forall fun k => rankOne_mem_compact _ _)
  { toFun := fun b => ⟨toOp b, hmem b⟩
    map_smul' := fun c b => Subtype.ext (Adjointable.ext fun x => by
      change j (MulOpposite.op ((c • b) * (j.adj x).unop)) = c • j (MulOpposite.op (b * (j.adj x).unop))
      rw [smul_mul_assoc]; exact j.map_smul c (MulOpposite.op (b * (j.adj x).unop)))
    map_zero' := Subtype.ext (Adjointable.ext fun x => by
      change j (MulOpposite.op (0 * (j.adj x).unop)) = 0
      rw [zero_mul]; exact j.map_zero)
    map_add' := fun b₁ b₂ => Subtype.ext (Adjointable.ext fun x => by
      change j (MulOpposite.op ((b₁ + b₂) * (j.adj x).unop)) =
        j (MulOpposite.op (b₁ * (j.adj x).unop)) + j (MulOpposite.op (b₂ * (j.adj x).unop))
      rw [add_mul]; exact j.map_add _ _)
    map_mul' := fun b₁ b₂ => Subtype.ext (Adjointable.ext fun x => by
      change j (MulOpposite.op (b₁ * b₂ * (j.adj x).unop)) =
        j (MulOpposite.op (b₁ * (j.adj (j (MulOpposite.op (b₂ * (j.adj x).unop)))).unop))
      rw [show j.adj (j (MulOpposite.op (b₂ * (j.adj x).unop))) = MulOpposite.op (b₂ * (j.adj x).unop) from
        congrArg (fun T : Adjointable B Bᵐᵒᵖ Bᵐᵒᵖ => T (MulOpposite.op (b₂ * (j.adj x).unop))) hj,
        MulOpposite.unop_op, mul_assoc])
    map_star' := fun b => Subtype.ext (Adjointable.ext fun x => by
      change j (MulOpposite.op (star b * (j.adj x).unop)) = (j.comp ((leftMulOp B b).comp j.adj)).adj x
      rw [Adjointable.adj_comp, Adjointable.adj_comp, Adjointable.adj_adj]; rfl) }

omit [IsSigmaUnital B] in
lemma stdSingle0_isometry :
    (StdHilbert.stdSingle B 0).adj.comp (StdHilbert.stdSingle B 0) = Adjointable.id B Bᵐᵒᵖ :=
  Adjointable.ext fun b => MulOpposite.unop_injective (by simp [StdHilbert.stdSingle])

lemma isoCorner_stdSingle0 :
    isoCorner (StdHilbert.stdSingle B 0) stdSingle0_isometry = stdCornerCompact B :=
  NonUnitalStarAlgHom.ext fun b => Subtype.ext <| by
    change (StdHilbert.stdSingle B 0).comp ((leftMulOp B b).comp (StdHilbert.stdSingle B 0).adj) =
      (stdCornerCompact B b).1
    exact Adjointable.ext fun v => StdHilbert.ext fun n => by
      change ((StdHilbert.stdSingle B 0) (leftMulOp B b ((StdHilbert.stdSingle B 0).adj v))).seq n =
        ((StdHilbert.stdProjRangeEmbed B 1) (cstarMatrixToAdjointable B 1 (CStarMatrix.ofMatrix fun _ _ => b)
          ((StdHilbert.stdProjRangeEmbed B 1).adj v))).seq n
      by_cases hn : n = 0
      · subst hn
        simp [StdHilbert.stdSingle, leftMulOp, StdHilbert.stdProjRangeEmbed,
          cstarMatrixToAdjointable, WithCStarModule.equiv_symm_pi_apply, MulOpposite.unop_mul]
        rfl
      · simp [StdHilbert.stdSingle, StdHilbert.stdProjRangeEmbed, hn, show ¬ n < 1 by omega]

private lemma stdCornerCompact_apply_seq_zero (b : B) (s : StdHilbert B) :
    ((stdCornerCompact B b).1 s).seq 0 = b * s.seq 0 := by
  rw [← isoCorner_stdSingle0 (B := B)]
  change ((StdHilbert.stdSingle B 0) (leftMulOp B b ((StdHilbert.stdSingle B 0).adj s))).seq 0 = b * s.seq 0
  simp [StdHilbert.stdSingle, leftMulOp, MulOpposite.unop_mul]

private lemma stdCornerCompact_apply_seq_ne_zero (b : B) (s : StdHilbert B) {k : ℕ} (hk : k ≠ 0) :
    ((stdCornerCompact B b).1 s).seq k = 0 := by
  rw [← isoCorner_stdSingle0 (B := B)]
  change ((StdHilbert.stdSingle B 0) (leftMulOp B b ((StdHilbert.stdSingle B 0).adj s))).seq k = 0
  simp [StdHilbert.stdSingle, hk]

private lemma K0_compactEquiv_naturality {B₁ B₂ : Type v}
    [NonUnitalCStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁] [IsSigmaUnital B₁]
    [NonUnitalCStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂] [IsSigmaUnital B₂]
    (ev : B₁ →⋆ₙₐ[ℂ] B₂)
    (α : CompactOps B₁ (StdHilbert B₁) →⋆ₙₐ[ℂ] CompactOps B₂ (StdHilbert B₂))
    (hsc : α.comp (stdCornerCompact B₁) = (stdCornerCompact B₂).comp ev)
    (y : K0 (CompactOps B₁ (StdHilbert B₁))) :
    K0.compactEquiv B₂ (K0.map α y) = K0.map ev (K0.compactEquiv B₁ y) := by
  have hsc_k0 : (K0.map α).comp (K0.map (stdCornerCompact B₁)) =
      (K0.map (stdCornerCompact B₂)).comp (K0.map ev) := by
    rw [← K0.map_comp, hsc, K0.map_comp]
  have hy : K0.map (stdCornerCompact B₁) (K0.compactEquiv B₁ y) = y := by
    rw [← K0.compactEquiv_symm_eq_map B₁]
    exact (K0.compactEquiv B₁).symm_apply_apply y
  have heq2 : K0.map α y = K0.map (stdCornerCompact B₂) (K0.map ev (K0.compactEquiv B₁ y)) := by
    calc K0.map α y
        = K0.map α (K0.map (stdCornerCompact B₁) (K0.compactEquiv B₁ y)) :=
            congrArg (K0.map α) hy.symm
      _ = ((K0.map α).comp (K0.map (stdCornerCompact B₁))) (K0.compactEquiv B₁ y) := rfl
      _ = ((K0.map (stdCornerCompact B₂)).comp (K0.map ev)) (K0.compactEquiv B₁ y) :=
            congrArg (fun T : K0 B₁ →+ K0 (CompactOps B₂ (StdHilbert B₂)) => T _) hsc_k0
      _ = K0.map (stdCornerCompact B₂) (K0.map ev (K0.compactEquiv B₁ y)) := rfl
  refine (congrArg (K0.compactEquiv B₂) heq2).trans ?_
  rw [← K0.compactEquiv_symm_eq_map B₂]
  exact (K0.compactEquiv B₂).apply_symm_apply _

/-- All adjointable isometries `j : Bᵐᵒᵖ → ℋ_B` yield the same map on `K₀`. -/
lemma K0_map_isoCorner_eq_stdCornerCompact
    (j : Adjointable B Bᵐᵒᵖ (StdHilbert B)) (hj : j.adj.comp j = Adjointable.id B Bᵐᵒᵖ) :
    K0.map (isoCorner j hj) = K0.map (stdCornerCompact B) := by
  let j₀ := StdHilbert.stdSingle B 0
  have hj₀ : j₀.adj.comp j₀ = Adjointable.id B Bᵐᵒᵖ := stdSingle0_isometry
  let iL := inlOp B (StdHilbert B) (StdHilbert B)
  let iR := inrOp B (StdHilbert B) (StdHilbert B)
  let jt (t : unitInterval) : Adjointable B Bᵐᵒᵖ (DirectSumMod B (StdHilbert B) (StdHilbert B)) :=
    (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) • (iL.comp j₀) +
    (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) • (iR.comp j)
  have hjt_iso : ∀ t, (jt t).adj.comp (jt t) = Adjointable.id B Bᵐᵒᵖ := fun t => by
    have hcs : (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) +
        (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) = 1 := by
      exact_mod_cast (by simpa only [sq] using Real.cos_sq_add_sin_sq (Real.pi / 2 * (t : ℝ)))
    refine Adjointable.ext fun b => ?_
    have h1 : ∀ y, j₀.adj (j₀ y) = y := fun y => congrArg (fun T => T y) hj₀
    have h2 : ∀ y, j.adj (j y) = y := fun y => congrArg (fun T => T y) hj
    let c : ℂ := Real.cos (Real.pi / 2 * (t : ℝ))
    let s : ℂ := Real.sin (Real.pi / 2 * (t : ℝ))
    have hiL_adj : ∀ u v, iL.adj ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (u, v)) = u := fun _ _ => rfl
    have hiR_adj : ∀ u v, iR.adj ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (u, v)) = v := fun _ _ => rfl
    change star c • j₀.adj (iL.adj (c • iL (j₀ b) + s • iR (j b))) +
        star s • j.adj (iR.adj (c • iL (j₀ b) + s • iR (j b))) = b
    rw [iL.adj.map_add, iL.adj.map_smul, iL.adj.map_smul,
        iR.adj.map_add, iR.adj.map_smul, iR.adj.map_smul]
    change star c • j₀.adj (c • j₀ b + s • 0) + star s • j.adj (c • 0 + s • j b) = b
    have hcs_conj : star c = c ∧ star s = s :=
      ⟨Complex.conj_ofReal (Real.cos (Real.pi / 2 * (t : ℝ))),
       Complex.conj_ofReal (Real.sin (Real.pi / 2 * (t : ℝ)))⟩
    rw [smul_zero, add_zero, smul_zero, zero_add,
        j₀.adj.map_smul, j.adj.map_smul, h1, h2, smul_smul, smul_smul,
        hcs_conj.1, hcs_conj.2, ← add_smul, hcs, one_smul]
  have hjt_cont : Continuous fun t : unitInterval => jt t := by
    have hcc : Continuous fun t : unitInterval => (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
    have hss : Continuous fun t : unitInterval => (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
    exact (hcc.smul continuous_const).add (hss.smul continuous_const)
  have hhom : K0.map (isoCorner (jt 0) (hjt_iso 0)) = K0.map (isoCorner (jt 1) (hjt_iso 1)) :=
    K0.map_eq_of_homotopic
      ⟨fun t => isoCorner (jt t) (hjt_iso t), rfl, rfl, fun b => by
        refine continuous_iff_continuousAt.mpr fun t₀ => ?_
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hjt_cont.continuousAt (x := t₀))
          (ε / (2 * (‖b‖ + 1))) (by positivity)
        refine ⟨δ, hδ, fun t ht => ?_⟩
        have hdt : ‖jt t - jt t₀‖ < ε / (2 * (‖b‖ + 1)) := by
          simpa only [dist_eq_norm] using hd ht
        change dist ((jt t).comp ((leftMulOp B b).comp (jt t).adj))
          ((jt t₀).comp ((leftMulOp B b).comp (jt t₀).adj)) < ε
        rw [dist_eq_norm]
        have hdecomp : (jt t).comp ((leftMulOp B b).comp (jt t).adj) -
            (jt t₀).comp ((leftMulOp B b).comp (jt t₀).adj) =
            (jt t - jt t₀).comp ((leftMulOp B b).comp (jt t).adj) +
            (jt t₀).comp ((leftMulOp B b).comp (jt t - jt t₀).adj) :=
          Adjointable.ext fun x => by simp [map_sub, Adjointable.adj_sub]
        have hnjt : ∀ s, ‖jt s‖ ≤ 1 := fun s => by
          have hsq : ‖jt s‖ ^ 2 ≤ 1 :=
            (Adjointable.norm_sq_le_norm_adj_comp_self (jt s)).trans
              (by rw [hjt_iso s]; exact Adjointable.norm_id_le_one)
          nlinarith [norm_nonneg (jt s)]
        have hnb : ‖leftMulOp B b‖ ≤ ‖b‖ :=
          (Adjointable.norm_le_iff (norm_nonneg b)).mpr fun y => by
            change ‖b * y.unop‖ ≤ ‖b‖ * ‖y.unop‖; exact norm_mul_le b y.unop
        calc ‖(jt t).comp ((leftMulOp B b).comp (jt t).adj) -
              (jt t₀).comp ((leftMulOp B b).comp (jt t₀).adj)‖
            ≤ ‖jt t - jt t₀‖ * (‖leftMulOp B b‖ * ‖(jt t).adj‖) +
              ‖jt t₀‖ * (‖leftMulOp B b‖ * ‖(jt t - jt t₀).adj‖) := by
              rw [hdecomp]
              exact (norm_add_le _ _).trans (add_le_add
                ((Adjointable.norm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (Adjointable.norm_comp_le _ _) (norm_nonneg _)))
                ((Adjointable.norm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (Adjointable.norm_comp_le _ _) (norm_nonneg _))))
          _ ≤ 2 * (‖b‖ + 1) * ‖jt t - jt t₀‖ := by
              rw [Adjointable.norm_adj, Adjointable.norm_adj]
              have h1 : ‖leftMulOp B b‖ * ‖jt t‖ ≤ ‖b‖ + 1 := by
                calc ‖leftMulOp B b‖ * ‖jt t‖
                    ≤ ‖b‖ * 1 := mul_le_mul hnb (hnjt t) (norm_nonneg _) (norm_nonneg b)
                  _ = ‖b‖ := mul_one _
                  _ ≤ ‖b‖ + 1 := by linarith
              have h2 : ‖jt t₀‖ * (‖leftMulOp B b‖ * ‖jt t - jt t₀‖) ≤ (‖b‖ + 1) * ‖jt t - jt t₀‖ := by
                calc ‖jt t₀‖ * (‖leftMulOp B b‖ * ‖jt t - jt t₀‖)
                    ≤ 1 * (‖b‖ * ‖jt t - jt t₀‖) :=
                      mul_le_mul (hnjt t₀) (mul_le_mul_of_nonneg_right hnb (norm_nonneg _))
                        (by positivity) zero_le_one
                  _ = ‖b‖ * ‖jt t - jt t₀‖ := by ring
                  _ ≤ (‖b‖ + 1) * ‖jt t - jt t₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              have h1' : ‖jt t - jt t₀‖ * (‖leftMulOp B b‖ * ‖jt t‖) ≤ (‖b‖ + 1) * ‖jt t - jt t₀‖ := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              linarith
          _ < 2 * (‖b‖ + 1) * (ε / (2 * (‖b‖ + 1))) :=
              mul_lt_mul_of_pos_left hdt (by positivity)
          _ = ε := by field_simp⟩
  have h0 : isoCorner (jt 0) (hjt_iso 0) = (compactDiagInl (B := B) (StdHilbert B)).comp (stdCornerCompact B) :=
    NonUnitalStarAlgHom.ext fun b => Subtype.ext <| by
      change (jt 0).comp ((leftMulOp B b).comp (jt 0).adj) = diagOp (stdCornerCompact B b).1 0
      rw [← isoCorner_stdSingle0 (B := B)]
      exact Adjointable.ext fun p =>
        (WithCStarModule.equiv Bᵐᵒᵖ (StdHilbert B × StdHilbert B)).injective (Prod.ext
          (by simp [jt, iL, iR, inlOp, Real.cos_zero, Real.sin_zero, diagOp_fst_val, j₀, isoCorner]; rfl)
          (by simp [jt, iL, iR, inlOp, Real.cos_zero, Real.sin_zero, diagOp_snd_val]))
  have h1 : isoCorner (jt 1) (hjt_iso 1) = (compactDiagInr (B := B) (StdHilbert B)).comp (isoCorner j hj) :=
    NonUnitalStarAlgHom.ext fun b => Subtype.ext <| by
      change (jt 1).comp ((leftMulOp B b).comp (jt 1).adj) = diagOp 0 (isoCorner j hj b).1
      exact Adjointable.ext fun p =>
        (WithCStarModule.equiv Bᵐᵒᵖ (StdHilbert B × StdHilbert B)).injective (Prod.ext
          (by simp [jt, iL, iR, inrOp, Real.cos_pi_div_two, Real.sin_pi_div_two, diagOp_fst_val])
          (by simp [jt, iL, iR, inrOp, Real.cos_pi_div_two, Real.sin_pi_div_two, diagOp_snd_val, isoCorner]; rfl))
  rw [h0, h1, K0.map_comp, K0.map_comp, ← K0_map_compactDiagInl_eq_inr] at hhom
  exact AddMonoidHom.ext fun x => (K0_map_compactDiagInl_injective (B := B) (StdHilbert B))
    (congrArg (fun T => T x) hhom.symm)

/-- Conjugation by any unitary `U : ℋ_B ≃ ℋ_B` induces the identity on `K₀(𝒦_B(ℋ_B))`. -/
lemma K0_map_compactConj_eq_id
    (U : AdjointableEquiv B (StdHilbert B) (StdHilbert B)) :
    K0.map (compactConj U) = AddMonoidHom.id (K0 (CompactOps B (StdHilbert B))) := by
  let j := U.toAdjointable.comp (StdHilbert.stdSingle B 0)
  have hj : j.adj.comp j = Adjointable.id B Bᵐᵒᵖ :=
    Adjointable.ext fun b => by
      change (StdHilbert.stdSingle B 0).adj (U.symm (U (StdHilbert.stdSingle B 0 b))) = b
      rw [U.left_inv]; exact congrArg (fun T => T b) stdSingle0_isometry
  have hcomp : (compactConj U).comp (stdCornerCompact B) = isoCorner j hj := by
    rw [← isoCorner_stdSingle0 (B := B)]
    exact NonUnitalStarAlgHom.ext fun b => Subtype.ext (Adjointable.ext fun x => rfl)
  apply AddMonoidHom.ext; intro y
  obtain ⟨x, hx⟩ := K0_map_stdCornerCompact_surjective (B := B) y
  rw [← hx, ← AddMonoidHom.comp_apply, ← K0.map_comp, hcomp, K0_map_isoCorner_eq_stdCornerCompact]
  rfl

/-- Embedding `𝒦_B(ℋ_B) →⋆ₙₐ 𝒦_B(ℋ_B)` via `Ad_Φ ∘ diagInl` induces the identity on `K₀`. -/
lemma K0_map_compactConj_diagInl_eq_id
    (Φ : AdjointableEquiv B (DirectSumMod B (StdHilbert B) (StdHilbert B)) (StdHilbert B)) :
    K0.map ((compactConj Φ).comp (compactDiagInl (B := B) (StdHilbert B))) =
      AddMonoidHom.id (K0 (CompactOps B (StdHilbert B))) := by
  let j := Φ.toAdjointable.comp ((inlOp B (StdHilbert B) (StdHilbert B)).comp (StdHilbert.stdSingle B 0))
  have hj : j.adj.comp j = Adjointable.id B Bᵐᵒᵖ :=
    Adjointable.ext fun b => by
      change (StdHilbert.stdSingle B 0).adj ((inlOp B (StdHilbert B) (StdHilbert B)).adj
        (Φ.symm (Φ (inlOp B (StdHilbert B) (StdHilbert B) (StdHilbert.stdSingle B 0 b))))) = b
      rw [Φ.left_inv]; exact congrArg (fun T => T b) stdSingle0_isometry
  have hcomp : ((compactConj Φ).comp (compactDiagInl (B := B) (StdHilbert B))).comp (stdCornerCompact B) =
      isoCorner j hj := by
    rw [← isoCorner_stdSingle0 (B := B)]
    exact NonUnitalStarAlgHom.ext fun b => Subtype.ext <| by
      change Φ.toAdjointable.comp ((diagOp ((StdHilbert.stdSingle B 0).comp
        ((leftMulOp B b).comp (StdHilbert.stdSingle B 0).adj)) 0).comp Φ.symm.toAdjointable) =
        j.comp ((leftMulOp B b).comp j.adj)
      exact Adjointable.ext fun x => by
        change Φ (diagOp ((StdHilbert.stdSingle B 0).comp ((leftMulOp B b).comp (StdHilbert.stdSingle B 0).adj)) 0 (Φ.symm x)) =
          Φ (inlOp B (StdHilbert B) (StdHilbert B) ((StdHilbert.stdSingle B 0) ((leftMulOp B b)
            ((StdHilbert.stdSingle B 0).adj ((inlOp B (StdHilbert B) (StdHilbert B)).adj (Φ.symm x))))))
        congr 1
        exact (WithCStarModule.equiv Bᵐᵒᵖ (StdHilbert B × StdHilbert B)).injective (Prod.ext
          (by simp [diagOp_fst_val, inlOp])
          (by simp [diagOp_snd_val, inlOp]))
  apply AddMonoidHom.ext; intro y
  obtain ⟨x, hx⟩ := K0_map_stdCornerCompact_surjective (B := B) y
  rw [← hx, ← AddMonoidHom.comp_apply, ← K0.map_comp, hcomp, K0_map_isoCorner_eq_stdCornerCompact]
  rfl

/-- `StdHilbert B` is countably generated whenever `B` is σ-unital. -/
lemma countablyGenerated_stdHilbert : CountablyGenerated B (StdHilbert B) := by
  obtain ⟨g, hg⟩ := IsSigmaUnital.out (B := B)
  let gen : ℕ → StdHilbert B := fun r =>
    StdHilbert.stdSingle B (Nat.unpair r).1 (MulOpposite.op (g (Nat.unpair r).2))
  refine ⟨gen, fun x => ?_⟩
  let S := Submodule.span ℂ { y : StdHilbert B | ∃ (r : ℕ) (b : B), y = rsmul (gen r) b }
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (StdHilbert.tendsto_stdProj_apply x) (ε / 2) (by linarith)
  by_cases hN0 : N = 0
  · refine ⟨0, S.zero_mem, ?_⟩
    have h0 := hN 0 (by omega)
    rw [show StdHilbert.stdProj B 0 x = 0 from StdHilbert.ext fun n => by simp [StdHilbert.stdProj],
      dist_comm] at h0
    linarith
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hcomp : ∀ k : ℕ, ∃ y ∈ Submodule.span ℂ { z : B | ∃ (m : ℕ) (b : B), z = g m * b },
      ‖x.seq k - y‖ < ε / (2 * (N : ℝ)) := fun k => by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (hg (x.seq k)) (ε / (2 * (N : ℝ))) (by positivity)
    exact ⟨y, hy, by simpa [dist_eq_norm] using hd⟩
  choose y hy hyd using hcomp
  have hlift : ∀ k : ℕ, StdHilbert.stdSingle B k (MulOpposite.op (y k)) ∈ S := fun k => by
    refine Submodule.span_induction (p := fun z _ => StdHilbert.stdSingle B k (MulOpposite.op z) ∈ S)
      ?_ ?_ ?_ ?_ (hy k)
    · rintro _ ⟨m, b, rfl⟩
      refine Submodule.subset_span ⟨Nat.pair k m, b, StdHilbert.ext fun n => ?_⟩
      by_cases hn : n = k <;>
        simp [gen, Nat.unpair_pair, StdHilbert.stdSingle_apply_seq, hn, rsmul, MulOpposite.op_mul]
    · rw [MulOpposite.op_zero, (StdHilbert.stdSingle B k).map_zero]; exact S.zero_mem
    · rintro a b _ _ ha hb
      rw [MulOpposite.op_add, (StdHilbert.stdSingle B k).map_add]; exact S.add_mem ha hb
    · rintro c a _ ha
      rw [MulOpposite.op_smul, (StdHilbert.stdSingle B k).map_smul]; exact S.smul_mem c ha
  let s : StdHilbert B := ∑ k ∈ Finset.range N, StdHilbert.stdSingle B k (MulOpposite.op (y k))
  have hs : s ∈ S := Submodule.sum_mem _ fun k _ => hlift k
  refine ⟨s, hs, ?_⟩
  rw [dist_eq_norm]
  have hsum_seq : ∀ (f : ℕ → StdHilbert B) (t : Finset ℕ) (n : ℕ),
      (∑ k ∈ t, f k).seq n = ∑ k ∈ t, (f k).seq n := fun f t n => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  have hdiff_s : StdHilbert.stdProj B N x - s =
      ∑ k ∈ Finset.range N, StdHilbert.stdSingle B k (MulOpposite.op (x.seq k - y k)) := by
    apply StdHilbert.ext; intro n
    change (StdHilbert.stdProj B N x).seq n - s.seq n = _
    rw [hsum_seq, hsum_seq]
    by_cases hn : n < N
    · rw [Finset.sum_eq_single n, Finset.sum_eq_single n]
      · simp [StdHilbert.stdProj, hn, StdHilbert.stdSingle_apply_seq]
      · intro k _ hk; simp [StdHilbert.stdSingle_apply_seq, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
      · intro k _ hk; simp [StdHilbert.stdSingle_apply_seq, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · have h1 : (StdHilbert.stdProj B N x).seq n = 0 := by simp [StdHilbert.stdProj, hn]
      rw [h1, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
      · intro k hk; simp [StdHilbert.stdSingle_apply_seq, show n ≠ k by have := Finset.mem_range.mp hk; omega]
      · intro k hk; simp [StdHilbert.stdSingle_apply_seq, show n ≠ k by have := Finset.mem_range.mp hk; omega]
  have hnorm_single : ∀ (k : ℕ) (b : B), ‖StdHilbert.stdSingle B k (MulOpposite.op b)‖ = ‖b‖ := fun k b => by
    rw [norm_eq_sqrt_norm_innerR_self (B := B), StdHilbert.innerR_eq,
      tsum_eq_single k fun n hn => by simp [StdHilbert.stdSingle_apply_seq, hn]]
    simp only [StdHilbert.stdSingle_apply_seq, ite_true, MulOpposite.unop_op]
    rw [CStarRing.norm_star_mul_self, Real.sqrt_mul_self (norm_nonneg b)]
  calc ‖x - s‖
      = ‖(x - StdHilbert.stdProj B N x) + (StdHilbert.stdProj B N x - s)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x - StdHilbert.stdProj B N x‖ + ‖StdHilbert.stdProj B N x - s‖ := norm_add_le _ _
    _ < ε / 2 + ∑ k ∈ Finset.range N, ‖x.seq k - y k‖ := by
        refine add_lt_add_of_lt_of_le (by
          have h0 := hN N le_rfl; rw [dist_eq_norm, norm_sub_rev] at h0; exact h0) ?_
        rw [hdiff_s]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (hnorm_single k _).le)
    _ < ε / 2 + ∑ _k ∈ Finset.range N, ε / (2 * (N : ℝ)) :=
        add_lt_add_right (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN0) fun k _ => hyd k) _
    _ = ε := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp; ring

private lemma isUnitary_diag2 {R : Type v} [CStarAlgebra R] (u₁ u₂ : unitary R) :
    (CStarMatrix.ofMatrix ![![u₁.1, 0], ![0, u₂.1]] : CStarMatrix (Fin 2) (Fin 2) R) ∈
      unitary (CStarMatrix (Fin 2) (Fin 2) R) := by
  let e : Mat 2 R ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) R := CStarMatrix.ofMatrixStarAlgEquiv
  let M : Mat 2 R := ![![u₁.1, 0], ![0, u₂.1]]
  have hstar_symm : ∀ a : CStarMatrix (Fin 2) (Fin 2) R, e.symm (star a) = star (e.symm a) :=
    fun a => e.symm.map_star' a
  have hM_star : star M = ![![star u₁.1, 0], ![0, star u₂.1]] := Matrix.ext fun a b => by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    fin_cases a <;> fin_cases b <;> simp [M, star_zero]
  constructor
  · apply e.symm.injective
    have h1 : e.symm (star (e M) * e M) = e.symm (star (e M)) * e.symm (e M) := map_mul e.symm _ _
    have h2 : e.symm (star (e M)) = star (e.symm (e M)) := hstar_symm _
    change e.symm (star (e M) * e M) = e.symm 1
    rw [h1, h2, e.symm_apply_apply, map_one]
    refine Matrix.ext fun a b => ?_
    have hmul : (star M * M) a b = ∑ r : Fin 2, star M a r * M r b := Matrix.mul_apply
    rw [hmul, hM_star, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.one_apply, (Unitary.mem_iff.mp u₁.2).1, (Unitary.mem_iff.mp u₂.2).1]
  · apply e.symm.injective
    have h1 : e.symm (e M * star (e M)) = e.symm (e M) * e.symm (star (e M)) := map_mul e.symm _ _
    have h2 : e.symm (star (e M)) = star (e.symm (e M)) := hstar_symm _
    change e.symm (e M * star (e M)) = e.symm 1
    rw [h1, h2, e.symm_apply_apply, map_one]
    refine Matrix.ext fun a b => ?_
    have hmul : (M * star M) a b = ∑ r : Fin 2, M a r * star M r b := Matrix.mul_apply
    rw [hmul, hM_star, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.one_apply, (Unitary.mem_iff.mp u₁.2).2, (Unitary.mem_iff.mp u₂.2).2]

private lemma starModule_cstarMatrix2 {R : Type v} [CStarAlgebra R] [StarModule ℂ R] :
    StarModule ℂ (CStarMatrix (Fin 2) (Fin 2) R) :=
  { star_smul := fun c x =>
      let e : Mat 2 R ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) R := CStarMatrix.ofMatrixStarAlgEquiv
      e.symm.injective (by
        have h1 : e.symm.toRingEquiv (star (c • x)) = star (e.symm.toRingEquiv (c • x)) := e.symm.map_star' _
        have h2 : e.symm.toRingEquiv (c • x) = c • e.symm.toRingEquiv x := map_smul e.symm c x
        have h3 : e.symm.toRingEquiv (star c • star x) = star c • e.symm.toRingEquiv (star x) :=
          map_smul e.symm (star c) (star x)
        have h4 : e.symm.toRingEquiv (star x) = star (e.symm.toRingEquiv x) := e.symm.map_star' x
        rw [h1, h2, h3, h4]
        exact star_smul c (e.symm.toRingEquiv x)) }

private lemma k1Unital_diag2_eq_add {R : Type v} [CStarAlgebra R]
    [PartialOrder R] [StarOrderedRing R] [StarModule ℂ R]
    (u₁ u₂ : unitary R) :
    letI : StarModule ℂ (CStarMatrix (Fin 2) (Fin 2) R) := starModule_cstarMatrix2
    K1Unital.classOf (mat1Unitary (⟨CStarMatrix.ofMatrix ![![u₁.1, 0], ![0, u₂.1]], isUnitary_diag2 u₁ u₂⟩ :
        unitary (CStarMatrix (Fin 2) (Fin 2) R))) =
      K1Unital.classOf (mat1Unitary (⟨CStarMatrix.ofMatrix ![![u₁.1, 0], ![0, 1]], isUnitary_diag2 u₁ 1⟩ :
        unitary (CStarMatrix (Fin 2) (Fin 2) R))) +
      K1Unital.classOf (mat1Unitary (⟨CStarMatrix.ofMatrix ![![u₂.1, 0], ![0, 1]], isUnitary_diag2 u₂ 1⟩ :
        unitary (CStarMatrix (Fin 2) (Fin 2) R))) := by
  letI : StarModule ℂ (CStarMatrix (Fin 2) (Fin 2) R) := starModule_cstarMatrix2
  let M2 := CStarMatrix (Fin 2) (Fin 2) R
  let e : Mat 2 R ≃⋆ₐ[ℂ] M2 := CStarMatrix.ofMatrixStarAlgEquiv
  let eL : Mat 2 R ≃L[ℂ] M2 := CStarMatrix.ofMatrixL
  have hstar_symm : ∀ a : M2, e.symm (star a) = star (e.symm a) := fun a => e.symm.map_star' a
  have hstar_fwd : ∀ M : Mat 2 R, e (star M) = star (e M) := fun M => e.map_star' M
  let u12M : Mat 2 R := ![![u₁.1, 0], ![0, u₂.1]]
  let u1dM : Mat 2 R := ![![u₁.1, 0], ![0, 1]]
  let u2rM : Mat 2 R := ![![1, 0], ![0, u₂.1]]
  let u2dM : Mat 2 R := ![![u₂.1, 0], ![0, 1]]
  let u12 : unitary M2 := ⟨e u12M, isUnitary_diag2 u₁ u₂⟩
  let u1d : unitary M2 := ⟨e u1dM, isUnitary_diag2 u₁ 1⟩
  let u2r : unitary M2 := ⟨e u2rM, isUnitary_diag2 1 u₂⟩
  let u2d : unitary M2 := ⟨e u2dM, isUnitary_diag2 u₂ 1⟩
  have hm12 : mat1Unitary u12 = mat1Unitary u1d * mat1Unitary u2r := Subtype.ext (Matrix.ext fun i j => by
    change u12.1 = ∑ k : Fin 1, (mat1Unitary u1d).1 i k * (mat1Unitary u2r).1 k j
    rw [Fin.sum_univ_one]
    change u12.1 = u1d.1 * u2r.1
    apply e.symm.injective; rw [map_mul]; refine Matrix.ext fun a b => ?_
    have hmul : (u1dM * u2rM) a b = ∑ r : Fin 2, u1dM a r * u2rM r b := Matrix.mul_apply
    change u12M a b = (u1dM * u2rM) a b
    rw [hmul, Fin.sum_univ_two]; fin_cases a <;> fin_cases b <;> simp [u12M, u1dM, u2rM])
  let rotM (t : unitInterval) : Mat 2 R :=
    let c : ℂ := Real.cos (Real.pi / 2 * (t : ℝ))
    let s : ℂ := Real.sin (Real.pi / 2 * (t : ℝ))
    ![![c • 1, (-s) • 1], ![s • 1, c • 1]]
  let rot (t : unitInterval) : unitary M2 :=
    ⟨e (rotM t), by
      let c : ℂ := Real.cos (Real.pi / 2 * (t : ℝ))
      let s : ℂ := Real.sin (Real.pi / 2 * (t : ℝ))
      have hcs : c * c + s * s = 1 := by
        change (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) +
          (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) = 1
        rw [← sq, ← sq]
        exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 2 * (t : ℝ))
      have hc : star c = c := Complex.conj_ofReal _
      have hs : star s = s := Complex.conj_ofReal _
      have hrstar : star (rotM t) = ![![c • 1, s • 1], ![(-s) • 1, c • 1]] := Matrix.ext fun a b => by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        fin_cases a <;> fin_cases b
        · change star (c • (1 : R)) = c • 1; rw [star_smul, hc, star_one]
        · change star (s • (1 : R)) = s • 1; rw [star_smul, hs, star_one]
        · change star ((-s) • (1 : R)) = (-s) • 1; rw [star_smul, star_neg, hs, star_one]
        · change star (c • (1 : R)) = c • 1; rw [star_smul, hc, star_one]
      have hsc_id : c * c + s * s = 1 := hcs
      have hss_id : s * s + c * c = 1 := by linear_combination hcs
      have hcs_zero : c * (-s) + s * c = 0 := by ring
      have hsc_zero : (-s) * c + c * s = 0 := by ring
      have hcs_zero' : s * c + c * (-s) = 0 := by ring
      have hsc_zero' : c * s + (-s) * c = 0 := by ring
      have hrotM_eq : rotM t = ![![c • 1, (-s) • 1], ![s • 1, c • 1]] := rfl
      constructor
      · apply e.symm.injective
        have h1 : e.symm (star (e (rotM t)) * e (rotM t)) = e.symm (star (e (rotM t))) * e.symm (e (rotM t)) := map_mul e.symm _ _
        have h2 : e.symm (star (e (rotM t))) = star (e.symm (e (rotM t))) := hstar_symm _
        change e.symm (star (e (rotM t)) * e (rotM t)) = e.symm 1
        rw [h1, h2, e.symm_apply_apply, map_one]; refine Matrix.ext fun a b => ?_
        have hmul : (star (rotM t) * rotM t) a b = ∑ r : Fin 2, star (rotM t) a r * rotM t r b := Matrix.mul_apply
        rw [hmul, hrstar, hrotM_eq, Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;>
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            one_ne_zero, zero_ne_one, ↓reduceIte, smul_mul_smul_comm, mul_one, neg_mul_neg,
            ← add_smul, hsc_id, hss_id, hcs_zero, hsc_zero, hcs_zero', hsc_zero', one_smul, zero_smul]
      · apply e.symm.injective
        have h1 : e.symm (e (rotM t) * star (e (rotM t))) = e.symm (e (rotM t)) * e.symm (star (e (rotM t))) := map_mul e.symm _ _
        have h2 : e.symm (star (e (rotM t))) = star (e.symm (e (rotM t))) := hstar_symm _
        change e.symm (e (rotM t) * star (e (rotM t))) = e.symm 1
        rw [h1, h2, e.symm_apply_apply, map_one]; refine Matrix.ext fun a b => ?_
        have hmul : (rotM t * star (rotM t)) a b = ∑ r : Fin 2, rotM t a r * star (rotM t) r b := Matrix.mul_apply
        rw [hmul, hrotM_eq, hrstar, Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;>
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            one_ne_zero, zero_ne_one, ↓reduceIte, smul_mul_smul_comm, mul_one, neg_mul_neg,
            ← add_smul, hsc_id, hss_id, hcs_zero, hsc_zero, hcs_zero', hsc_zero', one_smul, zero_smul]⟩
  have hrotM_cont : Continuous rotM := continuous_pi fun i => continuous_pi fun j => by
    have hcos : Continuous fun t : unitInterval => (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
    have hsin : Continuous fun t : unitInterval => (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
    fin_cases i <;> fin_cases j <;> dsimp only [rotM]
    · exact hcos.smul continuous_const
    · exact hsin.neg.smul continuous_const
    · exact hsin.smul continuous_const
    · exact hcos.smul continuous_const
  have hsw : K1Unital.classOf (mat1Unitary u2r) = K1Unital.classOf (mat1Unitary u2d) := by
    refine Quotient.sound (UOneEq.of_joined ⟨⟨fun t =>
      mat1Unitary (rot t * u2r * (rot t)⁻¹), ?_⟩, ?_, ?_⟩)
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      have heq : (fun t : unitInterval => (rot t).1 * u2r.1 * star (rot t).1) =
          fun t => e (rotM t * u2rM * star (rotM t)) := funext fun t => by
        change e (rotM t) * e u2rM * star (e (rotM t)) = e (rotM t * u2rM * star (rotM t))
        rw [← hstar_fwd (rotM t), ← map_mul e, ← map_mul e]
      change Continuous fun t : unitInterval => (rot t).1 * u2r.1 * star (rot t).1
      rw [heq]
      refine eL.continuous.comp ?_
      have hstarM : Continuous fun t : unitInterval => star (rotM t) :=
        continuous_pi fun a => continuous_pi fun b => by
          change Continuous fun t : unitInterval => star (rotM t b a)
          exact continuous_star.comp ((continuous_apply a).comp ((continuous_apply b).comp hrotM_cont))
      have hmul1 : Continuous fun t : unitInterval => rotM t * u2rM :=
        continuous_pi fun a => continuous_pi fun b => by
          have : (fun t : unitInterval => (rotM t * u2rM) a b) =
              fun t => ∑ r : Fin 2, rotM t a r * u2rM r b := funext fun _ => Matrix.mul_apply
          rw [this]
          exact continuous_finset_sum _ fun r _ =>
            ((continuous_apply r).comp ((continuous_apply a).comp hrotM_cont)).mul continuous_const
      refine continuous_pi fun a => continuous_pi fun b => ?_
      exact continuous_finset_sum (Finset.univ : Finset (Fin 2)) fun r _ =>
        ((continuous_apply r).comp ((continuous_apply a).comp hmul1)).mul
          ((continuous_apply b).comp ((continuous_apply r).comp hstarM))
    · apply Subtype.ext; refine Matrix.ext fun i j => ?_
      change (rot 0).1 * u2r.1 * star (rot 0).1 = u2r.1
      have h0 : rotM 0 = 1 := Matrix.ext fun a b => by
        fin_cases a <;> fin_cases b <;> simp [rotM, Real.cos_zero, Real.sin_zero]
      rw [show (rot 0).1 = 1 from by change e (rotM 0) = 1; rw [h0, map_one], star_one, one_mul, mul_one]
    · apply Subtype.ext; refine Matrix.ext fun i j => ?_
      change (rot 1).1 * u2r.1 * star (rot 1).1 = u2d.1
      apply e.symm.injective
      have h1m : e.symm.toRingEquiv ((rot 1).1 * u2r.1 * star (rot 1).1) =
          e.symm.toRingEquiv (rot 1).1 * e.symm.toRingEquiv u2r.1 * e.symm.toRingEquiv (star (rot 1).1) := by
        rw [map_mul, map_mul]
      have h2m : e.symm.toRingEquiv (star (rot 1).1) = star (e.symm.toRingEquiv (rot 1).1) :=
        e.symm.map_star' _
      rw [h1m, h2m]
      refine Matrix.ext fun a b => ?_
      have h1 : rotM 1 = (![![0, (-1 : R)], ![1, 0]] : Mat 2 R) := Matrix.ext fun r c => by
        fin_cases r <;> fin_cases c <;> simp [rotM, Real.cos_pi_div_two, Real.sin_pi_div_two]
      have h1s : star (rotM 1) = (![![0, (1 : R)], ![-1, 0]] : Mat 2 R) := Matrix.ext fun r c => by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        fin_cases r <;> fin_cases c <;> simp [h1, star_zero, star_one]
      have hM : rotM 1 * u2rM * star (rotM 1) = u2dM := Matrix.ext fun r c => by
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        fin_cases r <;> fin_cases c <;> simp [h1, u2rM, u2dM]
      exact congrFun (congrFun hM a) b
  change K1Unital.classOf (mat1Unitary u12) =
    K1Unital.classOf (mat1Unitary u1d) + K1Unital.classOf (mat1Unitary u2d)
  rw [hm12, K1Unital.classOf_mul, hsw]

private noncomputable def cornerCSHom (R : Type v) [NonUnitalCStarAlgebra R] :
    R →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) R :=
  { toFun := fun r => CStarMatrix.ofMatrix (cornerHom 2 (by norm_num) r)
    map_smul' := fun c r => CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cornerHom])
    map_zero' := CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cornerHom])
    map_add' := fun r s => CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cornerHom])
    map_mul' := fun r s => CStarMatrix.ofMatrix.symm.injective (map_mul (cornerHom 2 (by norm_num)) r s)
    map_star' := fun r => CStarMatrix.ofMatrix.symm.injective (map_star (cornerHom 2 (by norm_num)) r) }

private lemma k1Unital_map_cornerCS {Q : Type v} [CStarAlgebra Q]
    [PartialOrder Q] [StarOrderedRing Q] [StarModule ℂ Q]
    (u : unitary Q) :
    letI : StarModule ℂ (CStarMatrix (Fin 2) (Fin 2) Q) := starModule_cstarMatrix2
    K1.equivK1Unital (CStarMatrix (Fin 2) (Fin 2) Q) (K1.map (cornerCSHom Q)
      ((K1.equivK1Unital Q).symm (K1Unital.classOf (mat1Unitary u)))) =
    K1Unital.classOf (mat1Unitary ⟨CStarMatrix.ofMatrix ![![u.1, 0], ![0, 1]], isUnitary_diag2 u 1⟩) := by
  letI : StarModule ℂ (CStarMatrix (Fin 2) (Fin 2) Q) := starModule_cstarMatrix2
  let u1 : unitary (Unitization ℂ Q) :=
    ⟨Unitization.inl 1 + Unitization.inr (u.1 - 1), by
      have hu := Unitary.mem_iff.mp u.2
      constructor
      · apply Unitization.ext
        · simp [Unitization.fst_mul, Unitization.fst_star, Unitization.fst_add,
            Unitization.fst_inl, Unitization.fst_inr]
        · simp only [Unitization.snd_mul, Unitization.snd_star, Unitization.snd_add,
            Unitization.snd_inl, Unitization.snd_inr, Unitization.fst_star, Unitization.fst_add,
            Unitization.fst_inl, Unitization.fst_inr, star_one, star_zero, add_zero, zero_add,
            one_smul, star_sub]
          have hcalc : (u.1 - 1) + (star u.1 - 1) + (star u.1 - 1) * (u.1 - 1) = star u.1 * u.1 - 1 := by
            rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one]; abel
          rw [hcalc, hu.1, sub_self]; rfl
      · apply Unitization.ext
        · simp [Unitization.fst_mul, Unitization.fst_star, Unitization.fst_add,
            Unitization.fst_inl, Unitization.fst_inr]
        · simp only [Unitization.snd_mul, Unitization.snd_star, Unitization.snd_add,
            Unitization.snd_inl, Unitization.snd_inr, Unitization.fst_star, Unitization.fst_add,
            Unitization.fst_inl, Unitization.fst_inr, star_one, star_zero, add_zero, zero_add,
            one_smul, star_sub]
          have hcalc : (star u.1 - 1) + (u.1 - 1) + (u.1 - 1) * (star u.1 - 1) = u.1 * star u.1 - 1 := by
            rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one]; abel
          rw [hcalc, hu.2, sub_self]; rfl⟩
  let liftQ := Unitization.starLift (NonUnitalStarAlgHom.id ℂ Q)
  let liftM := Unitization.starLift (NonUnitalStarAlgHom.id ℂ (CStarMatrix (Fin 2) (Fin 2) Q))
  let mapC := Unitization.starMap (cornerCSHom Q)
  have hliftQ_cont : Continuous liftQ :=
    AddMonoidHomClass.continuous_of_bound liftQ 1 fun x => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le liftQ.toNonUnitalStarAlgHom x
  have hliftM_cont : Continuous liftM :=
    AddMonoidHomClass.continuous_of_bound liftM 1 fun x => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le liftM.toNonUnitalStarAlgHom x
  have hmapC_cont : Continuous mapC :=
    AddMonoidHomClass.continuous_of_bound mapC 1 fun x => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le mapC.toNonUnitalStarAlgHom x
  have hsym : (K1.equivK1Unital Q).symm (K1Unital.classOf (mat1Unitary u)) =
      K1Unital.classOf (mat1Unitary u1) := by
    apply (K1.equivK1Unital Q).injective
    rw [AddEquiv.apply_symm_apply]
    change K1Unital.classOf (mat1Unitary u) =
      K1Unital.map liftQ hliftQ_cont (K1Unital.classOf (mat1Unitary u1))
    rw [K1Unital.map_classOf]
    congr 1; apply Subtype.ext; refine Matrix.ext fun i j => ?_
    change u.1 = liftQ (Unitization.inl 1 + Unitization.inr (u.1 - 1))
    rw [map_add, show liftQ (Unitization.inl 1) = 1 from by simp [liftQ],
      show liftQ (Unitization.inr (u.1 - 1)) = u.1 - 1 from by
        change (Unitization.starLift.symm (Unitization.starLift (NonUnitalStarAlgHom.id ℂ Q))) (u.1 - 1) = u.1 - 1
        rw [Equiv.symm_apply_apply]; rfl,
      add_sub_cancel]
  rw [hsym]
  change K1Unital.map liftM hliftM_cont
      (K1Unital.map mapC hmapC_cont (K1Unital.classOf (mat1Unitary u1))) = _
  rw [K1Unital.map_classOf, K1Unital.map_classOf]
  congr 1; apply Subtype.ext; refine Matrix.ext fun i j => ?_
  apply (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 2) (A := Q)).symm.injective
  refine Matrix.ext fun a b => ?_
  change CStarMatrix.ofMatrix.symm (liftM (mapC (Unitization.inl 1 + Unitization.inr (u.1 - 1)))) a b =
    (![![u.1, 0], ![0, 1]] : Mat 2 Q) a b
  rw [map_add mapC, map_add liftM,
    show liftM (mapC (Unitization.inl 1)) = 1 from by rw [show mapC (Unitization.inl 1) = 1 from map_one mapC, map_one liftM],
    show liftM (mapC (Unitization.inr (u.1 - 1))) = cornerCSHom Q (u.1 - 1) from by
      rw [Unitization.starMap_inr]
      change (Unitization.starLift.symm (Unitization.starLift
        (NonUnitalStarAlgHom.id ℂ (CStarMatrix (Fin 2) (Fin 2) Q)))) (cornerCSHom Q (u.1 - 1)) =
        cornerCSHom Q (u.1 - 1)
      rw [Equiv.symm_apply_apply]; rfl,
    show CStarMatrix.ofMatrix.symm (1 + cornerCSHom Q (u.1 - 1)) =
      CStarMatrix.ofMatrix.symm 1 + CStarMatrix.ofMatrix.symm (cornerCSHom Q (u.1 - 1)) from
      map_add (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 2) (A := Q)).symm 1 _,
    show CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) Q) = 1 from
      map_one (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 2) (A := Q)).symm]
  fin_cases a <;> fin_cases b <;> simp [cornerCSHom, cornerHom, Matrix.one_apply]

private noncomputable def block2ConjHom
    (Φ₂ : AdjointableEquiv B (DirectSumMod B (StdHilbert B) (StdHilbert B)) (StdHilbert B)) :
    Mat 2 (Adjointable B (StdHilbert B) (StdHilbert B)) →⋆ₐ[ℂ]
      Adjointable B (StdHilbert B) (StdHilbert B) where
  toFun M := Φ₂.toAdjointable.comp ((blockOp2 (M 0 0) (M 0 1) (M 1 0) (M 1 1)).comp Φ₂.symm.toAdjointable)
  map_one' := Adjointable.ext fun x => by
    change Φ₂ (blockOp2 1 0 0 1 (Φ₂.symm x)) = x
    have : blockOp2 (1 : Adjointable B (StdHilbert B) (StdHilbert B)) 0 0 1 =
        Adjointable.id B (DirectSumMod B (StdHilbert B) (StdHilbert B)) :=
      Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ (StdHilbert B × StdHilbert B)).injective
        (Prod.ext
          (by change (1 : Adjointable B _ _) p.1 + (0 : Adjointable B _ _) p.2 = p.1; simp)
          (by change (0 : Adjointable B _ _) p.1 + (1 : Adjointable B _ _) p.2 = p.2; simp))
    rw [this]; exact Φ₂.right_inv x
  map_mul' M N := Adjointable.ext fun x => by
    change Φ₂ (blockOp2 _ _ _ _ (Φ₂.symm x)) = Φ₂ (blockOp2 _ _ _ _ (Φ₂.symm (Φ₂ (blockOp2 _ _ _ _ (Φ₂.symm x)))))
    rw [Φ₂.left_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    let q := WithCStarModule.equiv Bᵐᵒᵖ (StdHilbert B × StdHilbert B) (Φ₂.symm.toAdjointable.toFun x)
    refine congrArg Φ₂.toAdjointable ((WithCStarModule.equiv Bᵐᵒᵖ (StdHilbert B × StdHilbert B)).injective
      (Prod.ext ?_ ?_))
    · change (M 0 0 * N 0 0 + M 0 1 * N 1 0) q.1 + (M 0 0 * N 0 1 + M 0 1 * N 1 1) q.2 =
        (M 0 0) ((N 0 0) q.1 + (N 0 1) q.2) + (M 0 1) ((N 1 0) q.1 + (N 1 1) q.2)
      simp only [Adjointable.add_apply, Adjointable.mul_apply]
      rw [(M 0 0).map_add, (M 0 1).map_add]; abel
    · change (M 1 0 * N 0 0 + M 1 1 * N 1 0) q.1 + (M 1 0 * N 0 1 + M 1 1 * N 1 1) q.2 =
        (M 1 0) ((N 0 0) q.1 + (N 0 1) q.2) + (M 1 1) ((N 1 0) q.1 + (N 1 1) q.2)
      simp only [Adjointable.add_apply, Adjointable.mul_apply]
      rw [(M 1 0).map_add, (M 1 1).map_add]; abel
  map_zero' := Adjointable.ext fun x => by
    change Φ₂ (blockOp2 0 0 0 0 (Φ₂.symm x)) = 0
    have : blockOp2 (0 : Adjointable B (StdHilbert B) (StdHilbert B)) 0 0 0 =
        (0 : Adjointable B (DirectSumMod B (StdHilbert B) (StdHilbert B))
          (DirectSumMod B (StdHilbert B) (StdHilbert B))) :=
      Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ (StdHilbert B × StdHilbert B)).injective
        (Prod.ext
          (by change (0 : Adjointable B _ _) p.1 + (0 : Adjointable B _ _) p.2 = 0; simp)
          (by change (0 : Adjointable B _ _) p.1 + (0 : Adjointable B _ _) p.2 = 0; simp))
    rw [this]; exact Φ₂.toAdjointable.map_zero
  map_add' M N := Adjointable.ext fun x => by
    change Φ₂ (blockOp2 _ _ _ _ (Φ₂.symm x)) =
      Φ₂ (blockOp2 _ _ _ _ (Φ₂.symm x)) + Φ₂ (blockOp2 _ _ _ _ (Φ₂.symm x))
    rw [← Φ₂.toAdjointable.map_add]; congr 1
    exact (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by
      change ((M 0 0) _ + (N 0 0) _) + ((M 0 1) _ + (N 0 1) _) =
        ((M 0 0) _ + (M 0 1) _) + ((N 0 0) _ + (N 0 1) _); abel)
      (by
      change ((M 1 0) _ + (N 1 0) _) + ((M 1 1) _ + (N 1 1) _) =
        ((M 1 0) _ + (M 1 1) _) + ((N 1 0) _ + (N 1 1) _); abel))
  commutes' c := Adjointable.ext fun x => by
    change Φ₂ (blockOp2 (c • Adjointable.id B (StdHilbert B)) 0 0
      (c • Adjointable.id B (StdHilbert B)) (Φ₂.symm x)) = c • x
    have h : blockOp2 (c • Adjointable.id B (StdHilbert B)) 0 0
        (c • Adjointable.id B (StdHilbert B)) (Φ₂.symm x) = c • Φ₂.symm x :=
      (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (add_zero _) (zero_add _))
    rw [h, Φ₂.toAdjointable.map_smul, Φ₂.right_inv]
  map_star' M := Adjointable.ext fun x => by
    change Φ₂ (blockOp2 (star M 0 0) (star M 0 1) (star M 1 0) (star M 1 1) (Φ₂.symm x)) =
      (Φ₂.toAdjointable.comp ((blockOp2 (M 0 0) (M 0 1) (M 1 0) (M 1 1)).comp Φ₂.symm.toAdjointable)).adj x
    rw [Adjointable.adj_comp, Adjointable.adj_comp]; rfl

private lemma indexMap_conj_diagOp_core
    (S₁' S₂' S12 : Adjointable B (StdHilbert B) (StdHilbert B))
    (hL₁ : S₁'.adj.comp S₁' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hR₁ : S₁'.comp S₁'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hL₂ : S₂'.adj.comp S₂' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hR₂ : S₂'.comp S₂'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hL12 : S12.adj.comp S12 - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hR12 : S12.comp S12.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (α2 : CStarMatrix (Fin 2) (Fin 2) (CompactOps B (StdHilbert B)) →⋆ₙₐ[ℂ] CompactOps B (StdHilbert B))
    (β2 : CStarMatrix (Fin 2) (Fin 2) (Adjointable B (StdHilbert B) (StdHilbert B)) →⋆ₙₐ[ℂ]
      Adjointable B (StdHilbert B) (StdHilbert B))
    (γ2 : CStarMatrix (Fin 2) (Fin 2) (Calkin B (StdHilbert B)) →⋆ₙₐ[ℂ] Calkin B (StdHilbert B))
    (hleft2 : β2.comp (CStarMatrix.mapₙₐ (compactIncl B (StdHilbert B))) =
      (compactIncl B (StdHilbert B)).comp α2)
    (hright2 : γ2.comp (CStarMatrix.mapₙₐ (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom) =
      (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom.comp β2)
    (hinjCS : Function.Injective (CStarMatrix.mapₙₐ (compactIncl B (StdHilbert B)) :
      CStarMatrix (Fin 2) (Fin 2) (CompactOps B (StdHilbert B)) →⋆ₙₐ[ℂ]
      CStarMatrix (Fin 2) (Fin 2) (Adjointable B (StdHilbert B) (StdHilbert B))))
    (hsurjCS : Function.Surjective (CStarMatrix.mapₙₐ (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom :
      CStarMatrix (Fin 2) (Fin 2) (Adjointable B (StdHilbert B) (StdHilbert B)) →⋆ₙₐ[ℂ]
      CStarMatrix (Fin 2) (Fin 2) (Calkin B (StdHilbert B))))
    (hexCS : Function.Exact
      (CStarMatrix.mapₙₐ (compactIncl B (StdHilbert B)) :
        CStarMatrix (Fin 2) (Fin 2) (CompactOps B (StdHilbert B)) →⋆ₙₐ[ℂ]
        CStarMatrix (Fin 2) (Fin 2) (Adjointable B (StdHilbert B) (StdHilbert B)))
      (CStarMatrix.mapₙₐ (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom :
        CStarMatrix (Fin 2) (Fin 2) (Adjointable B (StdHilbert B) (StdHilbert B)) →⋆ₙₐ[ℂ]
        CStarMatrix (Fin 2) (Fin 2) (Calkin B (StdHilbert B))))
    (hα2_inv : (K0.map α2).comp (K0.map (cornerCSHom (CompactOps B (StdHilbert B)))) = AddMonoidHom.id _)
    (hγ2_one : γ2 1 = 1)
    (hβ2_dS : β2 (CStarMatrix.ofMatrix (diagSum (m := 1) (n := 1) (fun _ _ => S₁') (fun _ _ => S₂'))) = S12) :
    K0.compactEquiv B (K1.indexMap
      (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B))
      (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S12 hL12 hR12))))) =
    K0.compactEquiv B (K1.indexMap
      (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B))
      (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S₁' hL₁ hR₁))))) +
    K0.compactEquiv B (K1.indexMap
      (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B))
      (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S₂' hL₂ hR₂))))) := by
  let K := CompactOps B (StdHilbert B)
  let L := Adjointable B (StdHilbert B) (StdHilbert B)
  let Q := Calkin B (StdHilbert B)
  let π := calkinMk B (StdHilbert B)
  let csIn : CStarMatrix (Fin 2) (Fin 2) K →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) L :=
    CStarMatrix.mapₙₐ (compactIncl B (StdHilbert B))
  let csPi : CStarMatrix (Fin 2) (Fin 2) L →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) Q :=
    CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom
  have hnat := K1.indexMap_naturality
    hinjCS hsurjCS hexCS
    (compactIncl_injective (B := B) (E := StdHilbert B))
    (calkinMk_surjective (B := B) (E := StdHilbert B))
    (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
    α2 β2 γ2 hleft2 hright2
  have hnat_c := K1.indexMap_naturality
    (φ₁ := compactIncl B (StdHilbert B)) (ψ₁ := π.toNonUnitalStarAlgHom)
    (compactIncl_injective (B := B) (E := StdHilbert B)) (calkinMk_surjective (B := B) (E := StdHilbert B))
    (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
    hinjCS hsurjCS hexCS
    (cornerCSHom (CompactOps B (StdHilbert B))) (cornerCSHom L) (cornerCSHom Q)
    (NonUnitalStarAlgHom.ext fun k => CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cornerCSHom, cornerHom]))
    (NonUnitalStarAlgHom.ext fun T => CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cornerCSHom, cornerHom, π]))
  rw [← map_add]
  refine congrArg (K0.compactEquiv B) ?_
  let u₁ := calkinUnitaryOfFredholm S₁' hL₁ hR₁
  let u₂ := calkinUnitaryOfFredholm S₂' hL₂ hR₂
  let u12Q : unitary (CStarMatrix (Fin 2) (Fin 2) Q) :=
    ⟨CStarMatrix.ofMatrix ![![u₁.1, 0], ![0, u₂.1]], isUnitary_diag2 u₁ u₂⟩
  let u12cls : K1 (CStarMatrix (Fin 2) (Fin 2) Q) :=
    (K1.equivK1Unital (CStarMatrix (Fin 2) (Fin 2) Q)).symm (K1Unital.classOf (mat1Unitary u12Q))
  let γ2U : CStarMatrix (Fin 2) (Fin 2) Q →⋆ₐ[ℂ] Q :=
    { γ2 with
      map_one' := hγ2_one
      commutes' := fun c => by
        change γ2 (algebraMap ℂ _ c) = algebraMap ℂ Q c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hγ2_one] }
  have hγ2U_cont : Continuous γ2U :=
    AddMonoidHomClass.continuous_of_bound γ2U 1 fun x => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le γ2 x
  have hmap_u : K1.map γ2 u12cls =
      (K1.equivK1Unital Q).symm (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S12 hL12 hR12))) := by
    apply (K1.equivK1Unital Q).injective
    rw [show γ2 = γ2U.toNonUnitalStarAlgHom from rfl, Suspension.equivK1Unital_map_of_unital γ2U,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, K1Unital.map_classOf γ2U hγ2U_cont]
    refine congrArg K1Unital.classOf (Subtype.ext (Matrix.ext fun i j => ?_))
    let dS : Mat 2 L := diagSum (m := 1) (n := 1) (fun _ _ => S₁') (fun _ _ => S₂')
    have hu_eq : u12Q.1 = csPi (CStarMatrix.ofMatrix dS) :=
      CStarMatrix.ext fun a b => by
        change (![![u₁.1, 0], ![0, u₂.1]] : Mat 2 Q) a b = π (dS a b)
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact (map_zero π).symm
    change γ2 u12Q.1 = π S12
    rw [hu_eq]
    exact (congrFun (congrArg DFunLike.coe hright2) (CStarMatrix.ofMatrix dS)).trans (congrArg π hβ2_dS)
  have hidx_eq := congrFun (congrArg DFunLike.coe hnat) u12cls
  simp only [AddMonoidHom.comp_apply, hmap_u] at hidx_eq
  rw [← hidx_eq]
  have hsplit_u12 : u12cls =
      K1.map (cornerCSHom Q) ((K1.equivK1Unital Q).symm (K1Unital.classOf (mat1Unitary u₁))) +
      K1.map (cornerCSHom Q) ((K1.equivK1Unital Q).symm (K1Unital.classOf (mat1Unitary u₂))) := by
    apply (K1.equivK1Unital (CStarMatrix (Fin 2) (Fin 2) Q)).injective
    rw [map_add, AddEquiv.apply_symm_apply, k1Unital_map_cornerCS u₁, k1Unital_map_cornerCS u₂]
    exact k1Unital_diag2_eq_add u₁ u₂
  rw [hsplit_u12, map_add, map_add]
  have hterm : ∀ u : K1 Q,
      K0.map α2 (K1.indexMap hinjCS hsurjCS hexCS (K1.map (cornerCSHom Q) u)) =
      K1.indexMap
        (compactIncl_injective (B := B) (E := StdHilbert B))
        (calkinMk_surjective (B := B) (E := StdHilbert B))
        (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)) u := fun u => by
    have h1 := congrFun (congrArg DFunLike.coe hnat_c) u
    simp only [AddMonoidHom.comp_apply] at h1
    rw [← h1]
    have h2 := congrFun (congrArg DFunLike.coe hα2_inv)
      (K1.indexMap
        (φ := compactIncl B (StdHilbert B))
        (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
        (compactIncl_injective (B := B) (E := StdHilbert B))
        (calkinMk_surjective (B := B) (E := StdHilbert B))
        (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)) u)
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h2
    exact h2
  rw [hterm, hterm]

private lemma indexMap_conj_diagOp
    (Φ₂ : AdjointableEquiv B (DirectSumMod B (StdHilbert B) (StdHilbert B)) (StdHilbert B))
    (S₁' S₂' : Adjointable B (StdHilbert B) (StdHilbert B))
    (hL₁ : S₁'.adj.comp S₁' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hR₁ : S₁'.comp S₁'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hL₂ : S₂'.adj.comp S₂' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hR₂ : S₂'.comp S₂'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hL12 : (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable)).adj.comp
        (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable)) -
        Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hR12 : (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable)).comp
        (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable)).adj -
        Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B)) :
    K0.compactEquiv B (K1.indexMap
      (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B))
      (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm
          (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable)) hL12 hR12))))) =
    K0.compactEquiv B (K1.indexMap
      (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B))
      (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S₁' hL₁ hR₁))))) +
    K0.compactEquiv B (K1.indexMap
      (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B))
      (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S₂' hL₂ hR₂))))) := by
  let ι2L := block2ConjHom Φ₂
  -- Now compare `indexMap (π (Ad_Φ₂ (diagOp S₁' S₂')))` with `indexMap (diagSum (π S₁') (π S₂'))`
  let π := calkinMk B (StdHilbert B)
  let K := CompactOps B (StdHilbert B)
  let L := Adjointable B (StdHilbert B) (StdHilbert B)
  let Q := Calkin B (StdHilbert B)
  let csIn : CStarMatrix (Fin 2) (Fin 2) K →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) L :=
    CStarMatrix.mapₙₐ (compactIncl B (StdHilbert B))
  let csPi : CStarMatrix (Fin 2) (Fin 2) L →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) Q :=
    CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom
  let m2c := mat2CompactEquiv (B := B) (StdHilbert B)
  let α2 : CStarMatrix (Fin 2) (Fin 2) K →⋆ₙₐ[ℂ] K :=
    { toFun := fun M => (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm M))
      map_smul' := fun c M => by
        have h : CStarMatrix.ofMatrix.symm (c • M) = c • CStarMatrix.ofMatrix.symm M :=
          Matrix.ext fun _ _ => rfl
        change (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm (c • M))) =
          c • (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm M))
        rw [h, map_smul, map_smul]
      map_zero' := by
        have h : CStarMatrix.ofMatrix.symm (0 : CStarMatrix (Fin 2) (Fin 2) K) = 0 :=
          Matrix.ext fun _ _ => rfl
        change (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm 0)) = 0
        rw [h, map_zero, map_zero]
      map_add' := fun M N => by
        have h : CStarMatrix.ofMatrix.symm (M + N) = CStarMatrix.ofMatrix.symm M + CStarMatrix.ofMatrix.symm N :=
          Matrix.ext fun _ _ => rfl
        change (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm (M + N))) =
          (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm M)) + (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm N))
        rw [h, map_add, map_add]
      map_mul' := fun M N => by
        have h : CStarMatrix.ofMatrix.symm (M * N) = CStarMatrix.ofMatrix.symm M * CStarMatrix.ofMatrix.symm N :=
          Matrix.ext fun _ _ => rfl
        change (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm (M * N))) =
          (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm M)) * (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm N))
        rw [h, map_mul, map_mul]
      map_star' := fun M => by
        have h : CStarMatrix.ofMatrix.symm (star M) = star (CStarMatrix.ofMatrix.symm M) :=
          Matrix.ext fun _ _ => rfl
        change (compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm (star M))) =
          star ((compactConj Φ₂) (m2c (CStarMatrix.ofMatrix.symm M)))
        rw [h, map_star, map_star] }
  let β2 : CStarMatrix (Fin 2) (Fin 2) L →⋆ₙₐ[ℂ] L :=
    { toFun := fun M => ι2L (CStarMatrix.ofMatrix.symm M)
      map_smul' := fun c M => map_smul ι2L c (CStarMatrix.ofMatrix.symm M)
      map_zero' := map_zero ι2L
      map_add' := fun M N => map_add ι2L (CStarMatrix.ofMatrix.symm M) (CStarMatrix.ofMatrix.symm N)
      map_mul' := fun M N => map_mul ι2L (CStarMatrix.ofMatrix.symm M) (CStarMatrix.ofMatrix.symm N)
      map_star' := fun M => map_star ι2L (CStarMatrix.ofMatrix.symm M) }
  have hleft2 : β2.comp csIn = (compactIncl B (StdHilbert B)).comp α2 :=
    NonUnitalStarAlgHom.ext fun _ => Adjointable.ext fun _ => rfl
  let liftQ (M : CStarMatrix (Fin 2) (Fin 2) Q) : CStarMatrix (Fin 2) (Fin 2) L :=
    CStarMatrix.ofMatrix fun i j => Classical.choose (calkinMk_surjective (B := B) (E := StdHilbert B) (CStarMatrix.ofMatrix.symm M i j))
  have hliftQ : ∀ M, csPi (liftQ M) = M := fun M =>
    CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j =>
      Classical.choose_spec (calkinMk_surjective (B := B) (E := StdHilbert B) (CStarMatrix.ofMatrix.symm M i j)))
  have hexCS : Function.Exact csIn csPi := fun M =>
    ⟨fun h => by
      have hM : ∀ i j : Fin 2, ∃ k : K, compactIncl B (StdHilbert B) k = CStarMatrix.ofMatrix.symm M i j := fun i j =>
        ((exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)) _).mp
          (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm h) i) j)
      choose k hk using hM
      exact ⟨CStarMatrix.ofMatrix k, CStarMatrix.ext fun i j => hk i j⟩,
     by rintro ⟨k, rfl⟩
        exact CStarMatrix.ext fun i j =>
          ((exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)) _).mpr ⟨k i j, rfl⟩⟩
  have hinjCS : Function.Injective csIn := fun M N h =>
    CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun i j =>
      compactIncl_injective (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm h) i) j))
  have hsurjCS : Function.Surjective csPi := fun M => ⟨liftQ M, hliftQ M⟩
  have hkill_ker : ∀ D : CStarMatrix (Fin 2) (Fin 2) L, csPi D = 0 → π (β2 D) = 0 := fun D hD => by
    obtain ⟨k, hk⟩ := (hexCS D).mp hD
    rw [← hk, show β2 (csIn k) = compactIncl B (StdHilbert B) (α2 k) from
      congrFun (congrArg DFunLike.coe hleft2) k]
    exact ((exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)) _).mpr ⟨α2 k, rfl⟩
  have hcs_sub : ∀ x y, csPi (x - y) = csPi x - csPi y := map_sub csPi
  have hcs_add : ∀ x y, csPi (x + y) = csPi x + csPi y := map_add csPi
  have hcs_mul : ∀ x y, csPi (x * y) = csPi x * csPi y := map_mul csPi
  have hcs_star : ∀ x, csPi (star x) = star (csPi x) := map_star csPi
  have hcs_smul : ∀ (c : ℂ) x, csPi (c • x) = c • csPi x := map_smul csPi
  have hβ_sub : ∀ x y, β2 (x - y) = β2 x - β2 y := map_sub β2
  have hβ_add : ∀ x y, β2 (x + y) = β2 x + β2 y := map_add β2
  have hβ_mul : ∀ x y, β2 (x * y) = β2 x * β2 y := map_mul β2
  have hβ_star : ∀ x, β2 (star x) = star (β2 x) := map_star β2
  have hβ_smul : ∀ (c : ℂ) x, β2 (c • x) = c • β2 x := map_smul β2
  have hπ_sub : ∀ x y, π (x - y) = π x - π y := map_sub π
  have hπ_add : ∀ x y, π (x + y) = π x + π y := map_add π
  have hπ_mul : ∀ x y, π (x * y) = π x * π y := map_mul π
  have hπ_star : ∀ x, π (star x) = star (π x) := map_star π
  have hπ_smul : ∀ (c : ℂ) x, π (c • x) = c • π x := map_smul π
  let γ2 : CStarMatrix (Fin 2) (Fin 2) Q →⋆ₙₐ[ℂ] Q :=
    { toFun := fun M => π (β2 (liftQ M))
      map_smul' := fun c M => by
        change π (β2 (liftQ (c • M))) = c • π (β2 (liftQ M))
        have h := hkill_ker (liftQ (c • M) - c • liftQ M)
          (by rw [hcs_sub, hcs_smul, hliftQ, hliftQ, sub_self])
        rw [hβ_sub, hβ_smul, hπ_sub, hπ_smul, sub_eq_zero] at h
        exact h
      map_zero' := by
        change π (β2 (liftQ 0)) = 0
        exact hkill_ker _ (hliftQ 0)
      map_add' := fun M N => by
        change π (β2 (liftQ (M + N))) = π (β2 (liftQ M)) + π (β2 (liftQ N))
        have h := hkill_ker (liftQ (M + N) - (liftQ M + liftQ N))
          (by rw [hcs_sub, hcs_add, hliftQ, hliftQ, hliftQ, sub_self])
        rw [hβ_sub, hβ_add, hπ_sub, hπ_add, sub_eq_zero] at h
        exact h
      map_mul' := fun M N => by
        change π (β2 (liftQ (M * N))) = π (β2 (liftQ M)) * π (β2 (liftQ N))
        have h := hkill_ker (liftQ (M * N) - liftQ M * liftQ N)
          (by rw [hcs_sub, hcs_mul, hliftQ, hliftQ, hliftQ, sub_self])
        rw [hβ_sub, hβ_mul, hπ_sub, hπ_mul, sub_eq_zero] at h
        exact h
      map_star' := fun M => by
        change π (β2 (liftQ (star M))) = star (π (β2 (liftQ M)))
        have h := hkill_ker (liftQ (star M) - star (liftQ M))
          (by rw [hcs_sub, hcs_star, hliftQ, hliftQ, sub_self])
        rw [hβ_sub, hβ_star, hπ_sub, hπ_star, sub_eq_zero] at h
        exact h }
  have hright2 : γ2.comp csPi = π.toNonUnitalStarAlgHom.comp β2 :=
    NonUnitalStarAlgHom.ext fun M => by
      change π (β2 (liftQ (csPi M))) = π (β2 M)
      rw [← sub_eq_zero, ← map_sub π, ← map_sub β2]
      exact hkill_ker _ (by rw [map_sub csPi, hliftQ, sub_self])
  have hα2_inv : (K0.map α2).comp (K0.map (cornerCSHom K)) = AddMonoidHom.id _ := by
    rw [← K0.map_comp]
    have hc : α2.comp (cornerCSHom K) = (compactConj Φ₂).comp (compactDiagInl (B := B) (StdHilbert B)) :=
      NonUnitalStarAlgHom.ext fun k => Subtype.ext (Adjointable.ext fun x => by
        change Φ₂ (blockOp2 k.1 0 0 0 (Φ₂.symm x)) = Φ₂ (diagOp k.1 0 (Φ₂.symm x))
        rfl)
    rw [hc]; exact K0_map_compactConj_diagInl_eq_id Φ₂
  have hγ2_one : γ2 1 = 1 := by
    let d1 : Mat 2 L := diagSum (m := 1) (n := 1) (fun _ _ => (1 : L)) (fun _ _ => (1 : L))
    have hd1 : d1 = 1 := Matrix.ext fun a b => by
      fin_cases a <;> fin_cases b <;> rfl
    have h1 : (1 : CStarMatrix (Fin 2) (Fin 2) Q) = csPi (CStarMatrix.ofMatrix d1) := by
      apply (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin 2) (A := Q)).symm.injective
      refine Matrix.ext fun a b => ?_
      change (1 : Mat 2 Q) a b = π (d1 a b)
      rw [hd1]
      by_cases hab : a = b <;> simp [hab, Matrix.one_apply, map_one, map_zero]
    rw [h1]
    have hr := congrFun (congrArg DFunLike.coe hright2) (CStarMatrix.ofMatrix d1)
    refine hr.trans ?_
    change π (β2 (CStarMatrix.ofMatrix d1)) = 1
    have hβ2_d1 : β2 (CStarMatrix.ofMatrix d1) = 1 := Adjointable.ext fun x => by
      change Φ₂ (blockOp2 (d1 0 0) (d1 0 1) (d1 1 0) (d1 1 1) (Φ₂.symm x)) = x
      rw [hd1]
      simp only [Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have h1' : blockOp2 (1 : L) 0 0 1 (Φ₂.symm x) = Φ₂.symm x :=
        directSum_ext (by simp [blockOp2_fst_val]) (by simp [blockOp2_snd_val])
      rw [h1']; exact Φ₂.right_inv x
    rw [hβ2_d1, map_one]
  exact indexMap_conj_diagOp_core S₁' S₂'
    (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable))
    hL₁ hR₁ hL₂ hR₂ hL12 hR12 α2 β2 γ2 hleft2 hright2 hinjCS hsurjCS hexCS hα2_inv hγ2_one rfl


private def evenModDirectSumEquiv (E₁ E₂ : KasparovBimodule ℂ B)
    (hev_ds : ∀ p : DirectSumMod B E₁.carrier E₂.carrier,
      evenProj (E₁.directSum E₂) p = diagOp (evenProj E₁) (evenProj E₂) p) :
    AdjointableEquiv B (evenMod (E₁.directSum E₂))
      (DirectSumMod B (evenMod E₁) (evenMod E₂)) :=
  { toAdjointable :=
      { toFun := fun x =>
          (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            (⟨(WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) x.1).1, by
                have h := congrArg (fun q => (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) q).1)
                  ((hev_ds x.1).symm.trans x.2)
                simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                  add_zero, zero_add, Equiv.apply_symm_apply] at h
                exact h⟩,
             ⟨(WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) x.1).2, by
                have h := congrArg (fun q => (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) q).2)
                  ((hev_ds x.1).symm.trans x.2)
                simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                  add_zero, zero_add, Equiv.apply_symm_apply] at h
                exact h⟩)
        adjointFun := fun q =>
          let pq := WithCStarModule.equiv Bᵐᵒᵖ (evenMod E₁ × evenMod E₂) q
          ⟨(WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).symm (pq.1.1, pq.2.1),
           (hev_ds _).trans ((WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).injective
             (Prod.ext
               (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                     add_zero, zero_add, Equiv.apply_symm_apply]; exact pq.1.2)
               (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                     add_zero, zero_add, Equiv.apply_symm_apply]; exact pq.2.2)))⟩
        inner_map_left := fun _ _ => rfl }
    adj_comp_self := Adjointable.ext fun _ => rfl
    self_comp_adj := Adjointable.ext fun _ => rfl }

private def oddModDirectSumEquiv (E₁ E₂ : KasparovBimodule ℂ B)
    (hod_ds : ∀ p : DirectSumMod B E₁.carrier E₂.carrier,
      oddProj (E₁.directSum E₂) p = diagOp (oddProj E₁) (oddProj E₂) p) :
    AdjointableEquiv B (oddMod (E₁.directSum E₂))
      (DirectSumMod B (oddMod E₁) (oddMod E₂)) :=
  { toAdjointable :=
      { toFun := fun x =>
          (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            (⟨(WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) x.1).1, by
                have h := congrArg (fun q => (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) q).1)
                  ((hod_ds x.1).symm.trans x.2)
                simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                  add_zero, zero_add, Equiv.apply_symm_apply] at h
                exact h⟩,
             ⟨(WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) x.1).2, by
                have h := congrArg (fun q => (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) q).2)
                  ((hod_ds x.1).symm.trans x.2)
                simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                  add_zero, zero_add, Equiv.apply_symm_apply] at h
                exact h⟩)
        adjointFun := fun q =>
          let pq := WithCStarModule.equiv Bᵐᵒᵖ (oddMod E₁ × oddMod E₂) q
          ⟨(WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).symm (pq.1.1, pq.2.1),
           (hod_ds _).trans ((WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).injective
             (Prod.ext
               (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                     add_zero, zero_add, Equiv.apply_symm_apply]; exact pq.1.2)
               (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                     add_zero, zero_add, Equiv.apply_symm_apply]; exact pq.2.2)))⟩
        inner_map_left := fun _ _ => rfl }
    adj_comp_self := Adjointable.ext fun _ => rfl
    self_comp_adj := Adjointable.ext fun _ => rfl }

/-- Additivity of `toK0Raw` under direct sum of Kasparov bimodules. -/
lemma toK0Raw_directSum (E₁ E₂ : KasparovBimodule ℂ B) :
    toK0Raw (E₁.directSum E₂) = toK0Raw E₁ + toK0Raw E₂ := by
  have hev_ds_op : evenProj (E₁.directSum E₂) = diagOp (evenProj E₁) (evenProj E₂) :=
    Adjointable.ext fun p => directSum_ext (B := B) (E₁ := E₁.carrier) (E₂ := E₂.carrier)
      (by
        change (2 : ℂ)⁻¹ • ((diagOp (E₁.leftAct 1) (E₂.leftAct 1) p).1 +
            (diagOp (E₁.leftAct 1) (E₂.leftAct 1) (diagOp E₁.grading E₂.grading p)).1) =
          (diagOp (evenProj E₁) (evenProj E₂) p).1
        simp [evenProj, diagOp, blockOp])
      (by
        change (2 : ℂ)⁻¹ • ((diagOp (E₁.leftAct 1) (E₂.leftAct 1) p).2 +
            (diagOp (E₁.leftAct 1) (E₂.leftAct 1) (diagOp E₁.grading E₂.grading p)).2) =
          (diagOp (evenProj E₁) (evenProj E₂) p).2
        simp [evenProj, diagOp, blockOp])
  have hod_ds_op : oddProj (E₁.directSum E₂) = diagOp (oddProj E₁) (oddProj E₂) :=
    Adjointable.ext fun p => directSum_ext (B := B) (E₁ := E₁.carrier) (E₂ := E₂.carrier)
      (by
        change (2 : ℂ)⁻¹ • ((diagOp (E₁.leftAct 1) (E₂.leftAct 1) p).1 -
            (diagOp (E₁.leftAct 1) (E₂.leftAct 1) (diagOp E₁.grading E₂.grading p)).1) =
          (diagOp (oddProj E₁) (oddProj E₂) p).1
        simp [oddProj, diagOp, blockOp])
      (by
        change (2 : ℂ)⁻¹ • ((diagOp (E₁.leftAct 1) (E₂.leftAct 1) p).2 -
            (diagOp (E₁.leftAct 1) (E₂.leftAct 1) (diagOp E₁.grading E₂.grading p)).2) =
          (diagOp (oddProj E₁) (oddProj E₂) p).2
        simp [oddProj, diagOp, blockOp])
  have hev_ds : ∀ p : DirectSumMod B E₁.carrier E₂.carrier,
      evenProj (E₁.directSum E₂) p = diagOp (evenProj E₁) (evenProj E₂) p :=
    fun p => congrArg (fun T : Adjointable B (DirectSumMod B E₁.carrier E₂.carrier)
      (DirectSumMod B E₁.carrier E₂.carrier) => T p) hev_ds_op
  have hod_ds : ∀ p : DirectSumMod B E₁.carrier E₂.carrier,
      oddProj (E₁.directSum E₂) p = diagOp (oddProj E₁) (oddProj E₂) p :=
    fun p => congrArg (fun T : Adjointable B (DirectSumMod B E₁.carrier E₂.carrier)
      (DirectSumMod B E₁.carrier E₂.carrier) => T p) hod_ds_op
  let e10 := evenModDirectSumEquiv E₁ E₂ hev_ds
  let e11 := oddModDirectSumEquiv E₁ E₂ hod_ds
  let W₁₀ := (kasparov_stabilization (RangeProj.countablyGenerated (q := evenProj E₁) (hq := evenProj_isStarProjection E₁) E₁.countablyGenerated))
  let W₁₁ := (kasparov_stabilization (RangeProj.countablyGenerated (q := oddProj E₁) (hq := oddProj_isStarProjection E₁) E₁.countablyGenerated))
  let W₂₀ := (kasparov_stabilization (RangeProj.countablyGenerated (q := evenProj E₂) (hq := evenProj_isStarProjection E₂) E₂.countablyGenerated))
  let W₂₁ := (kasparov_stabilization (RangeProj.countablyGenerated (q := oddProj E₂) (hq := oddProj_isStarProjection E₂) E₂.countablyGenerated))
  let Φ₂ : AdjointableEquiv B (DirectSumMod B (StdHilbert B) (StdHilbert B)) (StdHilbert B) :=
    (kasparov_stabilization (countablyGenerated_stdHilbert (B := B)))
  let reassoc {X Y : Type v}
      [NormedAddCommGroup X] [NormedSpace ℂ X] [SMul Bᵐᵒᵖ X] [CStarModule Bᵐᵒᵖ X]
      [NormedAddCommGroup Y] [NormedSpace ℂ Y] [SMul Bᵐᵒᵖ Y] [CStarModule Bᵐᵒᵖ Y] :
      AdjointableEquiv B (DirectSumMod B (DirectSumMod B X Y) (StdHilbert B))
        (DirectSumMod B (DirectSumMod B X (StdHilbert B)) (DirectSumMod B Y (StdHilbert B))) :=
    (directSumAssocEquiv.trans
      (directSumMapEquiv (AdjointableEquiv.refl B _)
        (directSumMapEquiv (AdjointableEquiv.refl B _) Φ₂.symm))).trans
      ((directSumMapEquiv (AdjointableEquiv.refl B _)
        ((directSumAssocEquiv.symm.trans
          (directSumMapEquiv directSumCommEquiv (AdjointableEquiv.refl B _))).trans
          directSumAssocEquiv)).trans directSumAssocEquiv.symm)
  let S₁' := W₁₁.toAdjointable.comp ((diagOp (fredholmOp E₁) (Adjointable.id B (StdHilbert B))).comp W₁₀.symm.toAdjointable)
  let S₂' := W₂₁.toAdjointable.comp ((diagOp (fredholmOp E₂) (Adjointable.id B (StdHilbert B))).comp W₂₀.symm.toAdjointable)
  have hL₁ : S₁'.adj.comp S₁' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B) := by
    rw [show S₁' = W₁₁.toAdjointable.comp ((diagOp (fredholmOp E₁) (Adjointable.id B (StdHilbert B))).comp W₁₀.symm.toAdjointable) from rfl,
      conj_diagOp_left_sub_id (fredholmOp E₁) W₁₀ W₁₁]
    exact comp_compact_comp_r (F := DirectSumMod B (evenMod E₁) (StdHilbert B)) (G := StdHilbert B)
      W₁₀.toAdjointable W₁₀.symm.toAdjointable
      (diagOp_mem_compact (fredholmOp_left_compact E₁) (compactClosedStarIdeal B (StdHilbert B)).zero_mem)
  have hR₁ : S₁'.comp S₁'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B) := by
    rw [show S₁' = W₁₁.toAdjointable.comp ((diagOp (fredholmOp E₁) (Adjointable.id B (StdHilbert B))).comp W₁₀.symm.toAdjointable) from rfl,
      conj_diagOp_right_sub_id (fredholmOp E₁) W₁₀ W₁₁]
    exact comp_compact_comp_r (F := DirectSumMod B (oddMod E₁) (StdHilbert B)) (G := StdHilbert B)
      W₁₁.toAdjointable W₁₁.symm.toAdjointable
      (diagOp_mem_compact (fredholmOp_right_compact E₁) (compactClosedStarIdeal B (StdHilbert B)).zero_mem)
  have hL₂ : S₂'.adj.comp S₂' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B) := by
    rw [show S₂' = W₂₁.toAdjointable.comp ((diagOp (fredholmOp E₂) (Adjointable.id B (StdHilbert B))).comp W₂₀.symm.toAdjointable) from rfl,
      conj_diagOp_left_sub_id (fredholmOp E₂) W₂₀ W₂₁]
    exact comp_compact_comp_r (F := DirectSumMod B (evenMod E₂) (StdHilbert B)) (G := StdHilbert B)
      W₂₀.toAdjointable W₂₀.symm.toAdjointable
      (diagOp_mem_compact (fredholmOp_left_compact E₂) (compactClosedStarIdeal B (StdHilbert B)).zero_mem)
  have hR₂ : S₂'.comp S₂'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B) := by
    rw [show S₂' = W₂₁.toAdjointable.comp ((diagOp (fredholmOp E₂) (Adjointable.id B (StdHilbert B))).comp W₂₀.symm.toAdjointable) from rfl,
      conj_diagOp_right_sub_id (fredholmOp E₂) W₂₀ W₂₁]
    exact comp_compact_comp_r (F := DirectSumMod B (oddMod E₂) (StdHilbert B)) (G := StdHilbert B)
      W₂₁.toAdjointable W₂₁.symm.toAdjointable
      (diagOp_mem_compact (fredholmOp_right_compact E₂) (compactClosedStarIdeal B (StdHilbert B)).zero_mem)
  -- Apply `fredholmIndexWith` directly with `W₀ := Φ₂ ∘ (W₁₀ ⊕ W₂₀) ∘ reassoc ∘ (e10 ⊕ id)`
  -- and compare `u = diagSum (π S₁') (π S₂')` via `K1.indexMap_naturality`!
  let Φ₂_id : AdjointableEquiv B (StdHilbert B) (StdHilbert B) := AdjointableEquiv.refl B _
  let U₀ := ((directSumMapEquiv e10 Φ₂_id).trans reassoc).trans
    ((directSumMapEquiv W₁₀ W₂₀).trans Φ₂)
  let U₁ := ((directSumMapEquiv e11 Φ₂_id).trans reassoc).trans
    ((directSumMapEquiv W₁₁ W₂₁).trans Φ₂)
  have h1 : toK0Raw (E₁.directSum E₂) = fredholmIndexWith (fredholmOp (E₁.directSum E₂))
      (fredholmOp_left_compact _) (fredholmOp_right_compact _) U₀ U₁ :=
    fredholmIndexWith_indep _ _ _ _ U₀ _ U₁
  have h2 : toK0Raw E₁ = fredholmIndexWith (fredholmOp E₁)
      (fredholmOp_left_compact E₁) (fredholmOp_right_compact E₁) W₁₀ W₁₁ :=
    fredholmIndexWith_indep _ _ _ _ W₁₀ _ W₁₁
  have h3 : toK0Raw E₂ = fredholmIndexWith (fredholmOp E₂)
      (fredholmOp_left_compact E₂) (fredholmOp_right_compact E₂) W₂₀ W₂₁ :=
    fredholmIndexWith_indep _ _ _ _ W₂₀ _ W₂₁
  rw [h1, h2, h3]
  have hsym_ds_op : symmOp (E₁.directSum E₂) = diagOp (symmOp E₁) (symmOp E₂) :=
    Adjointable.ext fun p => directSum_ext (B := B) (E₁ := E₁.carrier) (E₂ := E₂.carrier)
      (by
        change (2 : ℂ)⁻¹ • ((diagOp E₁.op E₂.op p).1 + ((diagOp E₁.op E₂.op).adj p).1) =
          (diagOp (symmOp E₁) (symmOp E₂) p).1
        rw [diagOp_adj]; simp [symmOp, diagOp, blockOp])
      (by
        change (2 : ℂ)⁻¹ • ((diagOp E₁.op E₂.op p).2 + ((diagOp E₁.op E₂.op).adj p).2) =
          (diagOp (symmOp E₁) (symmOp E₂) p).2
        rw [diagOp_adj]; simp [symmOp, diagOp, blockOp])
  have hOp : U₁.toAdjointable.comp
      ((diagOp (fredholmOp (E₁.directSum E₂)) (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable) =
      Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable) :=
    Adjointable.ext fun x => by
      let z := Φ₂.symm x
      let a₁ := (W₁₀.symm z.1).1
      let t₁ := (W₁₀.symm z.1).2
      let a₂ := (W₂₀.symm z.2).1
      let t₂ := (W₂₀.symm z.2).2
      have hU0s : U₀.symm x = (WithCStarModule.equiv Bᵐᵒᵖ _).symm
          (e10.symm ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (a₁, a₂)),
           Φ₂ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (t₁, t₂))) := rfl
      have hmid_val : diagOp (fredholmOp (E₁.directSum E₂)) (Adjointable.id B (StdHilbert B)) (U₀.symm x) =
          (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            (e11.symm ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (fredholmOp E₁ a₁, fredholmOp E₂ a₂)),
             Φ₂ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (t₁, t₂))) := by
        rw [hU0s]
        refine (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext ?_ ?_)
        · refine RangeProj.ext ?_
          have hfst : (WithCStarModule.equiv Bᵐᵒᵖ _
              ((diagOp (fredholmOp (E₁.directSum E₂)) (Adjointable.id B (StdHilbert B))).toFun
                ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (e10.symm ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (a₁, a₂)),
                  Φ₂ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (t₁, t₂)))))).1 =
              fredholmOp (E₁.directSum E₂) (e10.symm ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (a₁, a₂))) := by
            rw [diagOp_fst_toFun]; rfl
          have he10_val : (e10.symm ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (a₁, a₂))).1 =
              (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).symm (a₁.1, a₂.1) := rfl
          have hstep1 : (fredholmOp (E₁.directSum E₂) (e10.symm ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (a₁, a₂)))).1 =
              oddProj (E₁.directSum E₂) (symmOp (E₁.directSum E₂)
                ((WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).symm (a₁.1, a₂.1))) :=
            congrArg (fun z => oddProj (E₁.directSum E₂) (symmOp (E₁.directSum E₂) z)) he10_val
          refine (congrArg Subtype.val hfst).trans (hstep1.trans ?_)
          change (oddProj (E₁.directSum E₂)) ((symmOp (E₁.directSum E₂))
            ((WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).symm (a₁.1, a₂.1))) = _
          have hs := congrArg (fun T : Adjointable B (DirectSumMod B E₁.carrier E₂.carrier)
              (DirectSumMod B E₁.carrier E₂.carrier) => T ((WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).symm (a₁.1, a₂.1))) hsym_ds_op
          have ho := congrArg (fun T : Adjointable B (DirectSumMod B E₁.carrier E₂.carrier)
              (DirectSumMod B E₁.carrier E₂.carrier) => T (diagOp (symmOp E₁) (symmOp E₂) ((WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).symm (a₁.1, a₂.1)))) hod_ds_op
          rw [hs, ho]
          refine (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).injective (Prod.ext ?_ ?_)
          · rw [diagOp_fst_toFun, diagOp_fst_toFun]; rfl
          · rw [diagOp_snd_toFun, diagOp_snd_toFun]; rfl
        · rw [diagOp_snd_toFun]; rfl
      change U₁ (diagOp (fredholmOp (E₁.directSum E₂)) (Adjointable.id B (StdHilbert B)) (U₀.symm x)) =
        Φ₂ (diagOp S₁' S₂' z)
      rw [hmid_val]
      change Φ₂ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
        (W₁₁ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (fredholmOp E₁ a₁, (Φ₂.symm (Φ₂ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (t₁, t₂)))).1)),
         W₂₁ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (fredholmOp E₂ a₂, (Φ₂.symm (Φ₂ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (t₁, t₂)))).2)))) = _
      rw [Φ₂.left_inv]
      simp only [directSum_symm_fst, directSum_symm_snd]
      refine congrArg Φ₂.toAdjointable (directSum_ext ?_ ?_)
      · rw [diagOp_fst_val]; dsimp only [S₁', a₁, t₁, z]
        exact congrArg W₁₁.toAdjointable (directSum_ext
          (by rw [Adjointable.comp_apply, diagOp_fst_val]; rfl)
          (by rw [Adjointable.comp_apply, diagOp_snd_val, Adjointable.id_apply]; rfl))
      · rw [diagOp_snd_val]; dsimp only [S₂', a₂, t₂, z]
        exact congrArg W₂₁.toAdjointable (directSum_ext
          (by rw [Adjointable.comp_apply, diagOp_fst_val]; rfl)
          (by rw [Adjointable.comp_apply, diagOp_snd_val, Adjointable.id_apply]; rfl))
  have hL12 : (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable)).adj.comp
      (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable)) -
      Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B) := by
    rw [← hOp, conj_diagOp_left_sub_id (fredholmOp (E₁.directSum E₂)) U₀ U₁]
    exact comp_compact_comp_r (F := DirectSumMod B (evenMod (E₁.directSum E₂)) (StdHilbert B))
      (G := StdHilbert B) U₀.toAdjointable U₀.symm.toAdjointable
      (diagOp_mem_compact (B := B) (E₁ := evenMod (E₁.directSum E₂)) (E₂ := StdHilbert B)
        (fredholmOp_left_compact (E₁.directSum E₂)) (compactClosedStarIdeal _ _).zero_mem)
  have hR12 : (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable)).comp
      (Φ₂.toAdjointable.comp ((diagOp S₁' S₂').comp Φ₂.symm.toAdjointable)).adj -
      Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B) := by
    rw [← hOp, conj_diagOp_right_sub_id (fredholmOp (E₁.directSum E₂)) U₀ U₁]
    exact comp_compact_comp_r (F := DirectSumMod B (oddMod (E₁.directSum E₂)) (StdHilbert B))
      (G := StdHilbert B) U₁.toAdjointable U₁.symm.toAdjointable
      (diagOp_mem_compact (B := B) (E₁ := oddMod (E₁.directSum E₂)) (E₂ := StdHilbert B)
        (fredholmOp_right_compact (E₁.directSum E₂)) (compactClosedStarIdeal _ _).zero_mem)
  dsimp only [fredholmIndexWith]
  refine Eq.trans ?_ (indexMap_conj_diagOp Φ₂ S₁' S₂' hL₁ hR₁ hL₂ hR₂ hL12 hR12)
  exact congrArg (fun u : unitary (Calkin B (StdHilbert B)) =>
    K0.compactEquiv B (K1.indexMap
      (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B))
      (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary u))))) (Subtype.ext (congrArg (calkinMk B (StdHilbert B)) hOp))

private lemma eval_calkin_index_nat (t : unitInterval) :
    ∃ γ : Calkin C(unitInterval, B) (StdHilbert C(unitInterval, B)) →⋆ₙₐ[ℂ]
        Calkin B (StdHilbert B),
      (∀ T, γ (calkinMk C(unitInterval, B) (StdHilbert C(unitInterval, B)) T) =
        calkinMk B (StdHilbert B)
          ((stdHilbertEvalEquiv (B := B) t).toAdjointable.comp
            ((pushforwardOp (evalHom B t) T).comp (stdHilbertEvalEquiv (B := B) t).symm.toAdjointable))) ∧
      (K0.map (evalHom B t)).comp
        ((K0.compactEquiv C(unitInterval, B)).toAddMonoidHom.comp
          (K1.indexMap (φ := compactIncl C(unitInterval, B) (StdHilbert C(unitInterval, B)))
            (ψ := (calkinMk C(unitInterval, B) (StdHilbert C(unitInterval, B))).toNonUnitalStarAlgHom)
            (compactIncl_injective (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B)))
            (calkinMk_surjective (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B)))
            (exact_compactIncl_calkinMk (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B))))) =
      (K0.compactEquiv B).toAddMonoidHom.comp
        ((K1.indexMap (φ := compactIncl B (StdHilbert B))
          (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
          (compactIncl_injective (B := B) (E := StdHilbert B))
          (calkinMk_surjective (B := B) (E := StdHilbert B))
          (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))).comp (K1.map γ)) := by
  let ev := evalHom B t
  let Ψ := stdHilbertEvalEquiv (B := B) t
  let α : CompactOps C(unitInterval, B) (StdHilbert C(unitInterval, B)) →⋆ₙₐ[ℂ]
      CompactOps B (StdHilbert B) :=
    (compactConj Ψ).comp (pushforwardCompactHom ev)
  let β : Adjointable C(unitInterval, B) (StdHilbert C(unitInterval, B)) (StdHilbert C(unitInterval, B)) →⋆ₙₐ[ℂ]
      Adjointable B (StdHilbert B) (StdHilbert B) :=
    { toFun := fun T => Ψ.toAdjointable.comp ((pushforwardOp ev T).comp Ψ.symm.toAdjointable)
      map_smul' := fun c T => Adjointable.ext fun x => by simp [pushforwardOp_smul]
      map_zero' := Adjointable.ext fun x => by simp [pushforwardOp_zero]
      map_add' := fun T₁ T₂ => Adjointable.ext fun x => by simp [pushforwardOp_add]
      map_mul' := fun T₁ T₂ => Adjointable.ext fun x => by
        change Ψ (pushforwardOp ev (T₁.comp T₂) (Ψ.symm x)) =
          Ψ (pushforwardOp ev T₁ (Ψ.symm (Ψ (pushforwardOp ev T₂ (Ψ.symm x)))))
        rw [Ψ.left_inv, pushforwardOp_comp]; rfl
      map_star' := fun T => Adjointable.ext fun x => by
        change Ψ (pushforwardOp ev T.adj (Ψ.symm x)) =
          (Ψ.toAdjointable.comp ((pushforwardOp ev T).comp Ψ.symm.toAdjointable)).adj x
        rw [Adjointable.adj_comp, Adjointable.adj_comp, pushforwardOp_adj]; rfl }
  have hleft : β.comp (compactIncl C(unitInterval, B) (StdHilbert C(unitInterval, B))) =
      (compactIncl B (StdHilbert B)).comp α :=
    NonUnitalStarAlgHom.ext fun K => Adjointable.ext fun x => rfl
  let πC := (calkinMk C(unitInterval, B) (StdHilbert C(unitInterval, B))).toNonUnitalStarAlgHom
  let πB := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom
  have hsurjC : Function.Surjective πC :=
    calkinMk_surjective (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B))
  have hexC : Function.Exact (compactIncl C(unitInterval, B) (StdHilbert C(unitInterval, B))) πC :=
    exact_compactIncl_calkinMk (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B))
  have hexB : Function.Exact (compactIncl B (StdHilbert B)) πB :=
    exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)
  let liftC (q : Calkin C(unitInterval, B) (StdHilbert C(unitInterval, B))) :=
    Classical.choose (hsurjC q)
  have hliftC : ∀ q, πC (liftC q) = q := fun q => Classical.choose_spec (hsurjC q)
  let γ : Calkin C(unitInterval, B) (StdHilbert C(unitInterval, B)) →⋆ₙₐ[ℂ]
      Calkin B (StdHilbert B) :=
    { toFun := fun q => πB (β (liftC q))
      map_smul' := fun c q => by
        change πB (β (liftC (c • q))) = c • πB (β (liftC q))
        rw [← map_smul πB, ← sub_eq_zero, ← map_sub πB]
        obtain ⟨k, hk⟩ := (hexC (liftC (c • q) - c • liftC q)).mp (by
          rw [map_sub πC, map_smul πC, hliftC, hliftC, sub_self])
        rw [show β (liftC (c • q)) - c • β (liftC q) = compactIncl B (StdHilbert B) (α k) by
          rw [← map_smul β, ← map_sub β, ← hk]
          exact congrFun (congrArg DFunLike.coe hleft) k]
        exact (hexB _).mpr ⟨α k, rfl⟩
      map_zero' := by
        change πB (β (liftC 0)) = 0
        obtain ⟨k, hk⟩ := (hexC (liftC 0)).mp (hliftC 0)
        rw [← hk, show β (compactIncl C(unitInterval, B) (StdHilbert C(unitInterval, B)) k) =
            compactIncl B (StdHilbert B) (α k) from
          congrFun (congrArg DFunLike.coe hleft) k]
        exact (hexB _).mpr ⟨α k, rfl⟩
      map_add' := fun q₁ q₂ => by
        change πB (β (liftC (q₁ + q₂))) = πB (β (liftC q₁)) + πB (β (liftC q₂))
        rw [← map_add πB, ← sub_eq_zero, ← map_sub πB]
        obtain ⟨k, hk⟩ := (hexC (liftC (q₁ + q₂) - (liftC q₁ + liftC q₂))).mp (by
          rw [map_sub πC, map_add πC, hliftC, hliftC, hliftC, sub_self])
        rw [show β (liftC (q₁ + q₂)) - (β (liftC q₁) + β (liftC q₂)) =
            compactIncl B (StdHilbert B) (α k) by
          rw [← map_add β, ← map_sub β, ← hk]
          exact congrFun (congrArg DFunLike.coe hleft) k]
        exact (hexB _).mpr ⟨α k, rfl⟩
      map_mul' := fun q₁ q₂ => by
        change πB (β (liftC (q₁ * q₂))) = πB (β (liftC q₁)) * πB (β (liftC q₂))
        rw [← map_mul πB, ← sub_eq_zero, ← map_sub πB]
        obtain ⟨k, hk⟩ := (hexC (liftC (q₁ * q₂) - liftC q₁ * liftC q₂)).mp (by
          rw [map_sub πC, map_mul πC, hliftC, hliftC, hliftC, sub_self])
        rw [show β (liftC (q₁ * q₂)) - β (liftC q₁) * β (liftC q₂) =
            compactIncl B (StdHilbert B) (α k) by
          rw [← map_mul β, ← map_sub β, ← hk]
          exact congrFun (congrArg DFunLike.coe hleft) k]
        exact (hexB _).mpr ⟨α k, rfl⟩
      map_star' := fun q => by
        rw [← map_star πB, ← sub_eq_zero, ← map_sub πB]
        obtain ⟨k, hk⟩ := (hexC (liftC (star q) - star (liftC q))).mp (by
          rw [map_sub πC, map_star πC, hliftC, hliftC, sub_self])
        rw [show β (liftC (star q)) - star (β (liftC q)) =
            compactIncl B (StdHilbert B) (α k) by
          rw [← map_star β, ← map_sub β, ← hk]
          exact congrFun (congrArg DFunLike.coe hleft) k]
        exact (hexB _).mpr ⟨α k, rfl⟩ }
  have hright : γ.comp πC = πB.comp β := NonUnitalStarAlgHom.ext fun T => by
    change πB (β (liftC (πC T))) = πB (β T)
    rw [← sub_eq_zero, ← map_sub πB, ← map_sub β]
    obtain ⟨k, hk⟩ := (hexC (liftC (πC T) - T)).mp (by
      rw [map_sub πC, hliftC, sub_self])
    rw [← hk, show β (compactIncl C(unitInterval, B) (StdHilbert C(unitInterval, B)) k) =
        compactIncl B (StdHilbert B) (α k) from
      congrFun (congrArg DFunLike.coe hleft) k]
    exact (hexB _).mpr ⟨α k, rfl⟩
  have hnat := K1.indexMap_naturality
    (compactIncl_injective (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B)))
    (calkinMk_surjective (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B)))
    (exact_compactIncl_calkinMk (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B)))
    (compactIncl_injective (B := B) (E := StdHilbert B))
    (calkinMk_surjective (B := B) (E := StdHilbert B))
    (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
    α β γ hleft hright
  have hα_comm : (K0.map ev).comp (K0.compactEquiv C(unitInterval, B)).toAddMonoidHom =
      (K0.compactEquiv B).toAddMonoidHom.comp (K0.map α) := by
    apply AddMonoidHom.ext; intro y
    have hsc : α.comp (stdCornerCompact C(unitInterval, B)) = (stdCornerCompact B).comp ev :=
      NonUnitalStarAlgHom.ext fun f => Subtype.ext (Adjointable.ext fun v => by
        have heq_op : Ψ.toAdjointable.comp (pushforwardOp ev (stdCornerCompact C(unitInterval, B) f).1) =
            (stdCornerCompact B (ev f)).1.comp Ψ.toAdjointable :=
          adjointable_ext_pushforward ev fun s e => StdHilbert.ext fun k => by
            rw [Adjointable.comp_apply, Adjointable.comp_apply, pushforwardOp_tmul]
            change (stdHilbertEvalEquiv t (pushTmul ev _ e)).seq k =
              ((stdCornerCompact B (ev f)).1 (stdHilbertEvalEquiv t (pushTmul ev s e))).seq k
            rw [stdHilbertEvalEquiv_tmul]
            by_cases hk : k = 0
            · subst hk
              rw [stdCornerCompact_apply_seq_zero, stdCornerCompact_apply_seq_zero,
                stdHilbertEvalEquiv_tmul]
              change (f t * s.seq 0 t) * e = f t * (s.seq 0 t * e)
              exact mul_assoc _ _ _
            · rw [stdCornerCompact_apply_seq_ne_zero _ _ hk,
                stdCornerCompact_apply_seq_ne_zero _ _ hk]
              change (0 : B) * e = 0; exact zero_mul e
        have h := congrArg (fun T : Adjointable B
            (Pushforward C(unitInterval, B) B (StdHilbert C(unitInterval, B)) ev) (StdHilbert B) => T (Ψ.symm v)) heq_op
        change Ψ (pushforwardOp ev (stdCornerCompact C(unitInterval, B) f).1 (Ψ.symm v)) =
          (stdCornerCompact B (ev f)).1 (Ψ (Ψ.symm v)) at h
        rw [Ψ.right_inv] at h; exact h)
    exact (K0_compactEquiv_naturality ev α hsc y).symm
  refine ⟨γ, fun T => congrFun (congrArg DFunLike.coe hright) T, ?_⟩
  apply AddMonoidHom.ext; intro u
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  have hc := congrFun (congrArg DFunLike.coe hα_comm)
    (K1.indexMap (φ := compactIncl C(unitInterval, B) (StdHilbert C(unitInterval, B)))
      (ψ := (calkinMk C(unitInterval, B) (StdHilbert C(unitInterval, B))).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B)))
      (calkinMk_surjective (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B)))
      (exact_compactIncl_calkinMk (B := C(unitInterval, B)) (E := StdHilbert C(unitInterval, B))) u)
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hc
  rw [hc, ← AddMonoidHom.comp_apply, hnat, AddMonoidHom.comp_apply]

/-- Homotopy invariance of `toK0Raw` via `RangeProj.pushforwardEquiv`, `stdHilbertEvalEquiv`,
`K1.indexMap_naturality`, and `K0.map_eq_of_homotopic`. -/
private lemma pushforward_eval_even_odd_eq (H : KasparovBimodule ℂ C(unitInterval, B)) (t : unitInterval) :
    evenProj (H.pushforward (evalHom B t)) = pushforwardOp (evalHom B t) (evenProj H) ∧
    oddProj (H.pushforward (evalHom B t)) = pushforwardOp (evalHom B t) (oddProj H) := by
  let ev := evalHom B t
  have hsub_tmul : ∀ (a c : H.carrier) (b : B),
      pushTmul ev (a - c) b = pushTmul ev a b - pushTmul ev c b := fun a c b => by
    rw [sub_eq_add_neg, pushTmul_add_left, ← neg_one_smul ℂ c, pushTmul_smul_left,
      neg_one_smul, ← sub_eq_add_neg]
  constructor
  · exact adjointable_ext_pushforward ev fun x b => by
      change (2 : ℂ)⁻¹ • (pushforwardOp ev (H.leftAct 1) (pushTmul ev x b) +
          pushforwardOp ev (H.leftAct 1) (pushforwardOp ev H.grading (pushTmul ev x b))) =
        pushforwardOp ev ((2 : ℂ)⁻¹ • (H.leftAct 1 + (H.leftAct 1).comp H.grading)) (pushTmul ev x b)
      simp only [pushforwardOp_tmul, Adjointable.smul_apply, Adjointable.add_apply,
        Adjointable.comp_apply, pushTmul_smul_left, pushTmul_add_left]
  · exact adjointable_ext_pushforward ev fun x b => by
      change (2 : ℂ)⁻¹ • (pushforwardOp ev (H.leftAct 1) (pushTmul ev x b) -
          pushforwardOp ev (H.leftAct 1) (pushforwardOp ev H.grading (pushTmul ev x b))) =
        pushforwardOp ev ((2 : ℂ)⁻¹ • (H.leftAct 1 - (H.leftAct 1).comp H.grading)) (pushTmul ev x b)
      simp only [pushforwardOp_tmul, Adjointable.smul_apply, Adjointable.sub_apply,
        Adjointable.comp_apply, pushTmul_smul_left, hsub_tmul]

private lemma pushforward_eval_stabilized_op_core
    {E0 E1 E0p E1p Hp H0d H1d H1 : Type v}
    [NormedAddCommGroup E0] [NormedSpace ℂ E0] [SMul Bᵐᵒᵖ E0] [CStarModule Bᵐᵒᵖ E0]
    [NormedAddCommGroup E1] [NormedSpace ℂ E1] [SMul Bᵐᵒᵖ E1] [CStarModule Bᵐᵒᵖ E1]
    [NormedAddCommGroup E0p] [NormedSpace ℂ E0p] [SMul Bᵐᵒᵖ E0p] [CStarModule Bᵐᵒᵖ E0p]
    [NormedAddCommGroup E1p] [NormedSpace ℂ E1p] [SMul Bᵐᵒᵖ E1p] [CStarModule Bᵐᵒᵖ E1p]
    [NormedAddCommGroup Hp] [NormedSpace ℂ Hp] [SMul Bᵐᵒᵖ Hp] [CStarModule Bᵐᵒᵖ Hp]
    [NormedAddCommGroup H0d] [NormedSpace ℂ H0d] [SMul Bᵐᵒᵖ H0d] [CStarModule Bᵐᵒᵖ H0d]
    [NormedAddCommGroup H1d] [NormedSpace ℂ H1d] [SMul Bᵐᵒᵖ H1d] [CStarModule Bᵐᵒᵖ H1d]
    [NormedAddCommGroup H1] [NormedSpace ℂ H1] [SMul Bᵐᵒᵖ H1] [CStarModule Bᵐᵒᵖ H1]
    (e0 : AdjointableEquiv B E0 E0p) (e1 : AdjointableEquiv B E1 E1p)
    (Ψ : AdjointableEquiv B Hp H1)
    (Φ₀ : AdjointableEquiv B H0d (DirectSumMod B E0p Hp))
    (Φ₁ : AdjointableEquiv B H1d (DirectSumMod B E1p Hp))
    (W₀p : AdjointableEquiv B H0d Hp) (W₁p : AdjointableEquiv B H1d Hp)
    (V₀ : AdjointableEquiv B (DirectSumMod B E0 H1) H1)
    (V₁ : AdjointableEquiv B (DirectSumMod B E1 H1) H1)
    (fHt : Adjointable B E0 E1) (fHp : Adjointable B E0p E1p)
    (Sp : Adjointable B Hp Hp)
    (hV0s : ∀ x, V₀.symm x = (WithCStarModule.equiv Bᵐᵒᵖ _).symm
      (e0.symm (Φ₀ (W₀p.symm (Ψ.symm x))).1, Ψ (Φ₀ (W₀p.symm (Ψ.symm x))).2))
    (hV1 : ∀ p, V₁ p = Ψ (W₁p (Φ₁.symm ((directSumMapEquiv e1 Ψ.symm) p))))
    (hSf : e1.toAdjointable.comp (fHt.comp e0.symm.toAdjointable) = fHp)
    (hSp : Sp = W₁p.toAdjointable.comp
      ((Φ₁.symm.toAdjointable.comp
        ((diagOp fHp (Adjointable.id B Hp)).comp Φ₀.toAdjointable)).comp
        W₀p.symm.toAdjointable)) :
    Ψ.toAdjointable.comp (Sp.comp Ψ.symm.toAdjointable) =
      V₁.toAdjointable.comp ((diagOp fHt (Adjointable.id B H1)).comp V₀.symm.toAdjointable) := by
  refine Adjointable.ext fun x => ?_
  change Ψ (Sp (Ψ.symm x)) = V₁ (diagOp fHt (Adjointable.id B H1) (V₀.symm x))
  rw [hSp, hV1, hV0s]
  let q := Φ₀ (W₀p.symm (Ψ.symm x))
  change Ψ (W₁p (Φ₁.symm (diagOp fHp (Adjointable.id B Hp) q))) =
    Ψ (W₁p (Φ₁.symm ((directSumMapEquiv e1 Ψ.symm)
      (diagOp fHt (Adjointable.id B H1) ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (e0.symm q.1, Ψ q.2))))))
  refine congrArg (fun z => Ψ (W₁p (Φ₁.symm z))) ?_
  refine (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext ?_ ?_)
  · rw [diagOp_fst_toFun]
    change fHp q.1 = e1 (((diagOp fHt (Adjointable.id B H1)).toFun
      ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (e0.symm q.1, Ψ q.2))).1)
    rw [diagOp_fst_val, directSum_symm_fst, ← hSf]; rfl
  · rw [diagOp_snd_toFun]
    change q.2 = Ψ.symm (((diagOp fHt (Adjointable.id B H1)).toFun
      ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (e0.symm q.1, Ψ q.2))).2)
    rw [diagOp_snd_val, directSum_symm_snd]
    exact (Ψ.left_inv q.2).symm

private lemma pushforward_eval_diag
    (H : KasparovBimodule ℂ C(unitInterval, B)) (t : unitInterval) :
    let ev := evalHom B t
    let Φ₀ := pushforwardDirectSumEquiv (ψ := ev) (E₁ := evenMod H) (E₂ := StdHilbert C(unitInterval, B))
    let Φ₁ := pushforwardDirectSumEquiv (ψ := ev) (E₁ := oddMod H) (E₂ := StdHilbert C(unitInterval, B))
    pushforwardOp ev (diagOp (fredholmOp H) (Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B)))) =
      Φ₁.symm.toAdjointable.comp
        ((diagOp (pushforwardOp ev (fredholmOp H))
            (Adjointable.id B (Pushforward C(unitInterval, B) B (StdHilbert C(unitInterval, B)) ev))).comp
          Φ₀.toAdjointable) := by
  intro ev Φ₀ Φ₁
  refine adjointable_ext_pushforward ev fun p b => ?_
  refine (Φ₁.left_inv _).symm.trans ((congrArg Φ₁.symm.toAdjointable ?_).trans (Φ₁.left_inv _))
  rw [Adjointable.comp_apply, Adjointable.comp_apply,
    show Φ₁ (Φ₁.symm _) = _ from Φ₁.right_inv _,
    pushforwardOp_tmul, pushforwardDirectSumEquiv_tmul, pushforwardDirectSumEquiv_tmul]
  refine (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext ?_ ?_)
  · rw [Equiv.apply_symm_apply, diagOp_fst_toFun, Equiv.apply_symm_apply,
      pushforwardOp_tmul, diagOp_fst_val]
  · rw [Equiv.apply_symm_apply, diagOp_snd_toFun, Equiv.apply_symm_apply,
      Adjointable.id_apply, diagOp_snd_val, Adjointable.id_apply]

private lemma pushforward_eval_fredholm
    (H : KasparovBimodule ℂ C(unitInterval, B)) (t : unitInterval)
    (hod_eq : oddProj (H.pushforward (evalHom B t)) = pushforwardOp (evalHom B t) (oddProj H))
    (e0 : AdjointableEquiv B (evenMod (H.pushforward (evalHom B t)))
      (Pushforward C(unitInterval, B) B (evenMod H) (evalHom B t)))
    (e1 : AdjointableEquiv B (oddMod (H.pushforward (evalHom B t)))
      (Pushforward C(unitInterval, B) B (oddMod H) (evalHom B t)))
    (he0_symm : ∀ w, (e0.symm w).1 =
      pushforwardOp (evalHom B t) (RangeProj.incl (evenProj H) (evenProj_isStarProjection H)) w)
    (he1_symm : ∀ w, (e1.symm w).1 =
      pushforwardOp (evalHom B t) (RangeProj.incl (oddProj H) (oddProj_isStarProjection H)) w) :
    e1.toAdjointable.comp ((fredholmOp (H.pushforward (evalHom B t))).comp e0.symm.toAdjointable) =
      pushforwardOp (evalHom B t) (fredholmOp H) := by
  let ev := evalHom B t
  let Ht := H.pushforward ev
  have hsym : symmOp Ht = pushforwardOp ev (symmOp H) := by
    dsimp only [symmOp, Ht]
    rw [pushforwardOp_smul, pushforwardOp_add, pushforwardOp_adj]
    rfl
  refine adjointable_ext_pushforward ev fun z b => ?_
  have h_odd_pf : IsStarProjection (pushforwardOp ev (oddProj H)) :=
    IsStarProjection.map (oddProj_isStarProjection H) (pushforwardAdjointableHom ev).toNonUnitalStarAlgHom
  let E1pf : AdjointableEquiv B (Pushforward C(unitInterval, B) B (oddMod H) ev)
      (RangeProj (pushforwardOp ev (oddProj H)) h_odd_pf) :=
    RangeProj.pushforwardEquiv ev (oddProj H) (oddProj_isStarProjection H)
      (pushforwardOp ev (oddProj H)) h_odd_pf rfl
  refine (E1pf.left_inv (e1 (fredholmOp Ht (e0.symm (pushTmul ev z b))))).symm.trans
    (Eq.trans (congrArg E1pf.symm.toAdjointable ?_)
      (E1pf.left_inv (pushforwardOp ev (fredholmOp H) (pushTmul ev z b))))
  refine RangeProj.ext ?_
  have hL : (E1pf (e1 (fredholmOp Ht (e0.symm (pushTmul ev z b))))).1 =
      oddProj Ht (symmOp Ht (e0.symm (pushTmul ev z b)).1) := by
    change pushforwardOp ev (RangeProj.incl (oddProj H) (oddProj_isStarProjection H))
      (e1 (fredholmOp Ht (e0.symm (pushTmul ev z b)))) = _
    rw [← he1_symm]; exact congrArg (fun w => (w : RangeProj _ _).1) (e1.left_inv _)
  rw [hL, hod_eq, hsym]
  have hR : (E1pf (pushforwardOp ev (fredholmOp H) (pushTmul ev z b))).1 =
      pushTmul ev (oddProj H (symmOp H z.1)) b := by
    rw [pushforwardOp_tmul]
    change pushforwardOp ev (RangeProj.incl (oddProj H) (oddProj_isStarProjection H))
      (pushTmul ev (fredholmOp H z) b) = pushTmul ev (oddProj H (symmOp H z.1)) b
    rw [pushforwardOp_tmul]; rfl
  rw [hR]
  have hE0 : (e0.symm (pushTmul ev z b)).1 = pushTmul ev z.1 b := by
    rw [he0_symm]
    change pushforwardOp ev (RangeProj.incl (evenProj H) (evenProj_isStarProjection H))
      (pushTmul ev z b) = pushTmul ev z.1 b
    rw [pushforwardOp_tmul]; rfl
  change pushforwardOp ev (oddProj H) (pushforwardOp ev (symmOp H) (e0.symm (pushTmul ev z b)).1) =
    pushTmul ev (oddProj H (symmOp H z.1)) b
  rw [hE0, pushforwardOp_tmul, pushforwardOp_tmul]

private lemma pushforward_eval_stabilized_op
    (H : KasparovBimodule ℂ C(unitInterval, B)) (t : unitInterval)
    (W₀ : AdjointableEquiv C(unitInterval, B)
      (DirectSumMod C(unitInterval, B) (evenMod H) (StdHilbert C(unitInterval, B)))
      (StdHilbert C(unitInterval, B)))
    (W₁ : AdjointableEquiv C(unitInterval, B)
      (DirectSumMod C(unitInterval, B) (oddMod H) (StdHilbert C(unitInterval, B)))
      (StdHilbert C(unitInterval, B)))
    (hev_eq : evenProj (H.pushforward (evalHom B t)) = pushforwardOp (evalHom B t) (evenProj H))
    (hod_eq : oddProj (H.pushforward (evalHom B t)) = pushforwardOp (evalHom B t) (oddProj H))
    (e0 : AdjointableEquiv B (evenMod (H.pushforward (evalHom B t)))
      (Pushforward C(unitInterval, B) B (evenMod H) (evalHom B t)))
    (e1 : AdjointableEquiv B (oddMod (H.pushforward (evalHom B t)))
      (Pushforward C(unitInterval, B) B (oddMod H) (evalHom B t)))
    (he0_symm : ∀ w, (e0.symm w).1 =
      pushforwardOp (evalHom B t) (RangeProj.incl (evenProj H) (evenProj_isStarProjection H)) w)
    (he1_symm : ∀ w, (e1.symm w).1 =
      pushforwardOp (evalHom B t) (RangeProj.incl (oddProj H) (oddProj_isStarProjection H)) w) :
    let ev := evalHom B t
    let Ψ := stdHilbertEvalEquiv (B := B) t
    let Ht := H.pushforward ev
    let S' := W₁.toAdjointable.comp
      ((diagOp (fredholmOp H) (Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B)))).comp
        W₀.symm.toAdjointable)
    let V₀ := (directSumMapEquiv e0 Ψ.symm).trans
      ((pushforwardDirectSumEquiv ev).symm.trans ((pushforwardOfEquiv ev W₀).trans Ψ))
    let V₁ := (directSumMapEquiv e1 Ψ.symm).trans
      ((pushforwardDirectSumEquiv ev).symm.trans ((pushforwardOfEquiv ev W₁).trans Ψ))
    Ψ.toAdjointable.comp ((pushforwardOp ev S').comp Ψ.symm.toAdjointable) =
      V₁.toAdjointable.comp
        ((diagOp (fredholmOp Ht) (Adjointable.id B (StdHilbert B))).comp V₀.symm.toAdjointable) := by
  intro ev Ψ Ht S' V₀ V₁
  let Φ₀ := pushforwardDirectSumEquiv (ψ := ev) (E₁ := evenMod H) (E₂ := StdHilbert C(unitInterval, B))
  let Φ₁ := pushforwardDirectSumEquiv (ψ := ev) (E₁ := oddMod H) (E₂ := StdHilbert C(unitInterval, B))
  have hdiag := pushforward_eval_diag H t
  have hSf := pushforward_eval_fredholm H t hod_eq e0 e1 he0_symm he1_symm
  have hW0_pf : pushforwardOp ev W₀.symm.toAdjointable = (pushforwardOfEquiv ev W₀).symm.toAdjointable :=
    Adjointable.ext fun _ => rfl
  have hW1_pf : pushforwardOp ev W₁.toAdjointable = (pushforwardOfEquiv ev W₁).toAdjointable :=
    Adjointable.ext fun _ => rfl
  have hS'_pf : pushforwardOp ev S' =
      (pushforwardOfEquiv ev W₁).toAdjointable.comp
        ((Φ₁.symm.toAdjointable.comp
            ((diagOp (pushforwardOp ev (fredholmOp H))
                (Adjointable.id B (Pushforward C(unitInterval, B) B (StdHilbert C(unitInterval, B)) ev))).comp
              Φ₀.toAdjointable)).comp
          (pushforwardOfEquiv ev W₀).symm.toAdjointable) :=
    (pushforwardOp_comp ev W₁.toAdjointable
      ((diagOp (fredholmOp H) (Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B)))).comp
        W₀.symm.toAdjointable)).trans
      (congrArg₂ Adjointable.comp hW1_pf
        ((pushforwardOp_comp ev
          (diagOp (fredholmOp H) (Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B))))
          W₀.symm.toAdjointable).trans
          (congrArg₂ Adjointable.comp hdiag hW0_pf)))
  exact pushforward_eval_stabilized_op_core e0 e1 Ψ Φ₀ Φ₁
    (pushforwardOfEquiv ev W₀) (pushforwardOfEquiv ev W₁) V₀ V₁
    (fredholmOp Ht) (pushforwardOp ev (fredholmOp H)) (pushforwardOp ev S')
    (fun _ => rfl) (fun _ => rfl) hSf hS'_pf

private lemma k1_map_calkin_eq (t : unitInterval)
    (γ : Calkin C(unitInterval, B) (StdHilbert C(unitInterval, B)) →⋆ₙₐ[ℂ] Calkin B (StdHilbert B))
    (hγ_eq : ∀ T, γ (calkinMk C(unitInterval, B) (StdHilbert C(unitInterval, B)) T) =
      calkinMk B (StdHilbert B) ((stdHilbertEvalEquiv (B := B) t).toAdjointable.comp
        ((pushforwardOp (evalHom B t) T).comp (stdHilbertEvalEquiv (B := B) t).symm.toAdjointable)))
    (S' : Adjointable C(unitInterval, B) (StdHilbert C(unitInterval, B)) (StdHilbert C(unitInterval, B)))
    (S1' : Adjointable B (StdHilbert B) (StdHilbert B))
    (hL' : S'.adj.comp S' - Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B)) ∈
      compactClosedStarIdeal C(unitInterval, B) (StdHilbert C(unitInterval, B)))
    (hR' : S'.comp S'.adj - Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B)) ∈
      compactClosedStarIdeal C(unitInterval, B) (StdHilbert C(unitInterval, B)))
    (hL1' : S1'.adj.comp S1' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hR1' : S1'.comp S1'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hβS' : (stdHilbertEvalEquiv (B := B) t).toAdjointable.comp
        ((pushforwardOp (evalHom B t) S').comp (stdHilbertEvalEquiv (B := B) t).symm.toAdjointable) = S1') :
    K1.map γ ((K1.equivK1Unital _).symm (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S' hL' hR')))) =
      (K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S1' hL1' hR1'))) := by
  let ev := evalHom B t
  let Ψ := stdHilbertEvalEquiv (B := B) t
  have hγ_one : γ 1 = 1 := by
    have h1C : calkinMk C(unitInterval, B) (StdHilbert C(unitInterval, B)) 1 = 1 := map_one _
    rw [← h1C, hγ_eq 1]
    have hp1 : pushforwardOp ev (1 : Adjointable C(unitInterval, B) (StdHilbert C(unitInterval, B)) (StdHilbert C(unitInterval, B))) =
        Adjointable.id B (Pushforward C(unitInterval, B) B (StdHilbert C(unitInterval, B)) ev) :=
      adjointable_ext_pushforward ev fun x b => by rw [pushforwardOp_tmul]; rfl
    have hconj1 : Ψ.toAdjointable.comp ((pushforwardOp ev 1).comp Ψ.symm.toAdjointable) = 1 := by
      rw [hp1]; exact Adjointable.ext fun x => Ψ.right_inv x
    rw [hconj1, map_one]
  let γU : Calkin C(unitInterval, B) (StdHilbert C(unitInterval, B)) →⋆ₐ[ℂ] Calkin B (StdHilbert B) :=
    { γ with
      map_one' := hγ_one
      commutes' := fun c => by
        change γ (algebraMap ℂ _ c) = algebraMap ℂ _ c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hγ_one] }
  have hγU_cont : Continuous γU :=
    AddMonoidHomClass.continuous_of_bound γU 1 fun x => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le γ x
  apply (K1.equivK1Unital (Calkin B (StdHilbert B))).injective
  rw [show γ = γU.toNonUnitalStarAlgHom from rfl, Suspension.equivK1Unital_map_of_unital γU,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, K1Unital.map_classOf γU hγU_cont]
  refine congrArg K1Unital.classOf (Subtype.ext (Matrix.ext fun i j => ?_))
  exact (hγ_eq S').trans (congrArg (calkinMk B (StdHilbert B)) hβS')

private noncomputable def rangeProjCastEquiv {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    {p q : Adjointable B E E} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p = q) :
    AdjointableEquiv B (RangeProj p hp) (RangeProj q hq) :=
  { toAdjointable :=
      { toFun := fun x => ⟨x.1, by change q x.1 = x.1; rw [← h]; exact x.2⟩
        adjointFun := fun y => ⟨y.1, by change p y.1 = y.1; rw [h]; exact y.2⟩
        inner_map_left := fun _ _ => rfl }
    adj_comp_self := Adjointable.ext fun _ => rfl
    self_comp_adj := Adjointable.ext fun _ => rfl }

private lemma toK0Raw_pushforward_eval_step (H : KasparovBimodule ℂ C(unitInterval, B)) (t : unitInterval)
    (W₀ : AdjointableEquiv C(unitInterval, B)
      (DirectSumMod C(unitInterval, B) (evenMod H) (StdHilbert C(unitInterval, B)))
      (StdHilbert C(unitInterval, B)))
    (W₁ : AdjointableEquiv C(unitInterval, B)
      (DirectSumMod C(unitInterval, B) (oddMod H) (StdHilbert C(unitInterval, B)))
      (StdHilbert C(unitInterval, B)))
    (V₀ : AdjointableEquiv B
      (DirectSumMod B (evenMod (H.pushforward (evalHom B t))) (StdHilbert B)) (StdHilbert B))
    (V₁ : AdjointableEquiv B
      (DirectSumMod B (oddMod (H.pushforward (evalHom B t))) (StdHilbert B)) (StdHilbert B))
    (hβ : (stdHilbertEvalEquiv (B := B) t).toAdjointable.comp
        ((pushforwardOp (evalHom B t)
          (W₁.toAdjointable.comp
            ((diagOp (fredholmOp H)
              (Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B)))).comp
              W₀.symm.toAdjointable))).comp
         (stdHilbertEvalEquiv (B := B) t).symm.toAdjointable) =
      V₁.toAdjointable.comp
        ((diagOp (fredholmOp (H.pushforward (evalHom B t)))
          (Adjointable.id B (StdHilbert B))).comp V₀.symm.toAdjointable)) :
    K0.map (evalHom B t) (fredholmIndexWith (fredholmOp H)
      (fredholmOp_left_compact H) (fredholmOp_right_compact H) W₀ W₁) =
    fredholmIndexWith (fredholmOp (H.pushforward (evalHom B t)))
      (fredholmOp_left_compact (H.pushforward (evalHom B t)))
      (fredholmOp_right_compact (H.pushforward (evalHom B t))) V₀ V₁ := by
  let S' := W₁.toAdjointable.comp
    ((diagOp (fredholmOp H) (Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B)))).comp
      W₀.symm.toAdjointable)
  have hL' : S'.adj.comp S' - Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B)) ∈
      compactClosedStarIdeal C(unitInterval, B) (StdHilbert C(unitInterval, B)) := by
    rw [show S' = W₁.toAdjointable.comp ((diagOp (fredholmOp H) (Adjointable.id _ _)).comp W₀.symm.toAdjointable) from rfl,
      conj_diagOp_left_sub_id (fredholmOp H) W₀ W₁]
    exact comp_compact_comp_r (F := DirectSumMod C(unitInterval, B) (evenMod H) (StdHilbert C(unitInterval, B)))
      (G := StdHilbert C(unitInterval, B)) W₀.toAdjointable W₀.symm.toAdjointable
      (diagOp_mem_compact (fredholmOp_left_compact H) (compactClosedStarIdeal _ _).zero_mem)
  have hR' : S'.comp S'.adj - Adjointable.id C(unitInterval, B) (StdHilbert C(unitInterval, B)) ∈
      compactClosedStarIdeal C(unitInterval, B) (StdHilbert C(unitInterval, B)) := by
    rw [show S' = W₁.toAdjointable.comp ((diagOp (fredholmOp H) (Adjointable.id _ _)).comp W₀.symm.toAdjointable) from rfl,
      conj_diagOp_right_sub_id (fredholmOp H) W₀ W₁]
    exact comp_compact_comp_r (F := DirectSumMod C(unitInterval, B) (oddMod H) (StdHilbert C(unitInterval, B)))
      (G := StdHilbert C(unitInterval, B)) W₁.toAdjointable W₁.symm.toAdjointable
      (diagOp_mem_compact (fredholmOp_right_compact H) (compactClosedStarIdeal _ _).zero_mem)
  let Ht := H.pushforward (evalHom B t)
  let S1' := V₁.toAdjointable.comp
    ((diagOp (fredholmOp Ht) (Adjointable.id B (StdHilbert B))).comp V₀.symm.toAdjointable)
  have hL1' : S1'.adj.comp S1' - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B) := by
    rw [show S1' = V₁.toAdjointable.comp ((diagOp (fredholmOp Ht) (Adjointable.id _ _)).comp V₀.symm.toAdjointable) from rfl,
      conj_diagOp_left_sub_id (fredholmOp Ht) V₀ V₁]
    exact comp_compact_comp_r (F := DirectSumMod B (evenMod Ht) (StdHilbert B))
      (G := StdHilbert B) V₀.toAdjointable V₀.symm.toAdjointable
      (diagOp_mem_compact (fredholmOp_left_compact Ht) (compactClosedStarIdeal _ _).zero_mem)
  have hR1' : S1'.comp S1'.adj - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B) := by
    rw [show S1' = V₁.toAdjointable.comp ((diagOp (fredholmOp Ht) (Adjointable.id _ _)).comp V₀.symm.toAdjointable) from rfl,
      conj_diagOp_right_sub_id (fredholmOp Ht) V₀ V₁]
    exact comp_compact_comp_r (F := DirectSumMod B (oddMod Ht) (StdHilbert B))
      (G := StdHilbert B) V₁.toAdjointable V₁.symm.toAdjointable
      (diagOp_mem_compact (fredholmOp_right_compact Ht) (compactClosedStarIdeal _ _).zero_mem)
  obtain ⟨γ, hγ_eq, hγ_idx⟩ := eval_calkin_index_nat (B := B) t
  dsimp only [fredholmIndexWith]
  have hc := congrFun (congrArg DFunLike.coe hγ_idx)
    ((K1.equivK1Unital _).symm (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S' hL' hR'))))
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hc
  rw [hc]
  exact congrArg (fun u => K0.compactEquiv B (K1.indexMap
    (φ := compactIncl B (StdHilbert B))
    (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
    (compactIncl_injective (B := B) (E := StdHilbert B))
    (calkinMk_surjective (B := B) (E := StdHilbert B))
    (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)) u))
    (k1_map_calkin_eq t γ hγ_eq S' S1' hL' hR' hL1' hR1' hβ)

private lemma toK0Raw_eq_fredholmIndexWith {A : Type v}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [IsSigmaUnital A]
    (E : KasparovBimodule ℂ A)
    (U₀ : AdjointableEquiv A (DirectSumMod A (evenMod E) (StdHilbert A)) (StdHilbert A))
    (U₁ : AdjointableEquiv A (DirectSumMod A (oddMod E) (StdHilbert A)) (StdHilbert A)) :
    toK0Raw E = fredholmIndexWith (fredholmOp E) (fredholmOp_left_compact E) (fredholmOp_right_compact E) U₀ U₁ :=
  fredholmIndexWith_indep (fredholmOp E) (fredholmOp_left_compact E) (fredholmOp_right_compact E)
    (kasparov_stabilization (RangeProj.countablyGenerated E.countablyGenerated)) U₀
    (kasparov_stabilization (RangeProj.countablyGenerated E.countablyGenerated)) U₁

private noncomputable def evalEvenEquiv (H : KasparovBimodule ℂ C(unitInterval, B)) (t : unitInterval)
    (hev_eq : evenProj (H.pushforward (evalHom B t)) = pushforwardOp (evalHom B t) (evenProj H)) :
    AdjointableEquiv B (evenMod (H.pushforward (evalHom B t)))
      (Pushforward C(unitInterval, B) B (evenMod H) (evalHom B t)) :=
  let ev := evalHom B t
  let j := pushforwardOp ev (RangeProj.incl (evenProj H) (evenProj_isStarProjection H))
  have hj_iso : j.adj.comp j = Adjointable.id B _ := by
    rw [← pushforwardOp_adj, ← pushforwardOp_comp, RangeProj.incl_adj_comp_incl, pushforwardOp_id]
  have hj_rng : j.comp j.adj = evenProj (H.pushforward ev) := by
    rw [hev_eq, ← pushforwardOp_adj, ← pushforwardOp_comp, RangeProj.incl_comp_incl_adj]
  { toAdjointable :=
      { toFun := fun y => j.adj y.1
        adjointFun := fun x => ⟨j x, by
          change evenProj (H.pushforward ev) (j x) = j x
          rw [← hj_rng]; change j (j.adj (j x)) = j x
          exact congrArg j (congrArg (fun T => T x) hj_iso)⟩
        inner_map_left := fun y x => Adjointable.inner_map_left j.adj y.1 x }
    adj_comp_self := Adjointable.ext fun y => Subtype.ext (by
      change j (j.adj y.1) = y.1
      exact (congrArg (fun T => T y.1) hj_rng).trans y.2)
    self_comp_adj := Adjointable.ext fun x => congrArg (fun T => T x) hj_iso }

private noncomputable def evalOddEquiv (H : KasparovBimodule ℂ C(unitInterval, B)) (t : unitInterval)
    (hod_eq : oddProj (H.pushforward (evalHom B t)) = pushforwardOp (evalHom B t) (oddProj H)) :
    AdjointableEquiv B (oddMod (H.pushforward (evalHom B t)))
      (Pushforward C(unitInterval, B) B (oddMod H) (evalHom B t)) :=
  let ev := evalHom B t
  let j := pushforwardOp ev (RangeProj.incl (oddProj H) (oddProj_isStarProjection H))
  have hj_iso : j.adj.comp j = Adjointable.id B _ := by
    rw [← pushforwardOp_adj, ← pushforwardOp_comp, RangeProj.incl_adj_comp_incl, pushforwardOp_id]
  have hj_rng : j.comp j.adj = oddProj (H.pushforward ev) := by
    rw [hod_eq, ← pushforwardOp_adj, ← pushforwardOp_comp, RangeProj.incl_comp_incl_adj]
  { toAdjointable :=
      { toFun := fun y => j.adj y.1
        adjointFun := fun x => ⟨j x, by
          change oddProj (H.pushforward ev) (j x) = j x
          rw [← hj_rng]; change j (j.adj (j x)) = j x
          exact congrArg j (congrArg (fun T => T x) hj_iso)⟩
        inner_map_left := fun y x => Adjointable.inner_map_left j.adj y.1 x }
    adj_comp_self := Adjointable.ext fun y => Subtype.ext (by
      change j (j.adj y.1) = y.1
      exact (congrArg (fun T => T y.1) hj_rng).trans y.2)
    self_comp_adj := Adjointable.ext fun x => congrArg (fun T => T x) hj_iso }

private lemma toK0Raw_pushforward_eval (H : KasparovBimodule ℂ C(unitInterval, B)) (t : unitInterval) :
    K0.map (evalHom B t) (toK0Raw H) = toK0Raw (H.pushforward (evalHom B t)) := by
  let ev := evalHom B t
  let Ψ := stdHilbertEvalEquiv (B := B) t
  obtain ⟨hev_eq, hod_eq⟩ := pushforward_eval_even_odd_eq H t
  let W₀ := kasparov_stabilization (RangeProj.countablyGenerated (q := evenProj H)
    (hq := evenProj_isStarProjection H) H.countablyGenerated)
  let W₁ := kasparov_stabilization (RangeProj.countablyGenerated (q := oddProj H)
    (hq := oddProj_isStarProjection H) H.countablyGenerated)
  let e0 := evalEvenEquiv H t hev_eq
  let e1 := evalOddEquiv H t hod_eq
  let V₀ := (directSumMapEquiv e0 Ψ.symm).trans
    ((pushforwardDirectSumEquiv ev).symm.trans ((pushforwardOfEquiv ev W₀).trans Ψ))
  let V₁ := (directSumMapEquiv e1 Ψ.symm).trans
    ((pushforwardDirectSumEquiv ev).symm.trans ((pushforwardOfEquiv ev W₁).trans Ψ))
  rw [toK0Raw_eq_fredholmIndexWith H W₀ W₁, toK0Raw_eq_fredholmIndexWith (H.pushforward ev) V₀ V₁]
  exact toK0Raw_pushforward_eval_step H t W₀ W₁ V₀ V₁
    (pushforward_eval_stabilized_op H t W₀ W₁ hev_eq hod_eq e0 e1 (fun _ => rfl) (fun _ => rfl))

/-- Homotopy invariance of `toK0Raw` via `RangeProj.pushforwardEquiv`, `stdHilbertEvalEquiv`,
`K1.indexMap_naturality`, and `K0.map_eq_of_homotopic`. -/
lemma toK0Raw_homotopic {E₀ E₁ : KasparovBimodule ℂ B}
    (h : KasparovBimodule.Homotopic E₀ E₁) :
    toK0Raw E₀ = toK0Raw E₁ := by
  obtain ⟨H, h₀, h₁⟩ := h
  have hev_hom : K0.map (evalHom B 0) = K0.map (evalHom B 1) :=
    K0.map_eq_of_homotopic ⟨fun t => evalHom B t, rfl, rfl, fun f => f.continuous⟩
  rw [← toK0Raw_eq_of_unitaryEquiv h₀, ← toK0Raw_pushforward_eval H 0, hev_hom,
    toK0Raw_pushforward_eval H 1, toK0Raw_eq_of_unitaryEquiv h₁]

/-- The classical homomorphism `KK(ℂ, B) →+ K₀(B)` sending a Kasparov `(ℂ, B)`-bimodule to the
stabilized Fredholm index of its odd self-adjoint operator on the `φ(1)`-corner. -/
noncomputable def KK.toK0 : KK ℂ B →+ K0 B where
  toFun := Quotient.lift toK0Raw fun _ _ h => toK0Raw_homotopic h
  map_zero' := by
    change toK0Raw (KasparovBimodule.zero ℂ B) = 0
    have hsub : Subsingleton (evenMod (KasparovBimodule.zero ℂ B)) :=
      ⟨fun a b => RangeProj.ext (by
        have h0 : (KasparovBimodule.zero ℂ B).leftAct 1 = 0 := rfl
        have ha : a.1 = 0 := a.2.symm.trans (by simp [evenProj, h0])
        have hb : b.1 = 0 := b.2.symm.trans (by simp [evenProj, h0])
        exact ha.trans hb.symm)⟩
    have hsub' : Subsingleton (oddMod (KasparovBimodule.zero ℂ B)) :=
      ⟨fun a b => RangeProj.ext (by
        have h0 : (KasparovBimodule.zero ℂ B).leftAct 1 = 0 := rfl
        have ha : a.1 = 0 := a.2.symm.trans (by simp [oddProj, h0])
        have hb : b.1 = 0 := b.2.symm.trans (by simp [oddProj, h0])
        exact ha.trans hb.symm)⟩
    let W₀ := (kasparov_stabilization (RangeProj.countablyGenerated (q := evenProj (KasparovBimodule.zero ℂ B)) (hq := evenProj_isStarProjection _) (KasparovBimodule.zero ℂ B).countablyGenerated))
    let W₁ := (kasparov_stabilization (RangeProj.countablyGenerated (q := oddProj (KasparovBimodule.zero ℂ B)) (hq := oddProj_isStarProjection _) (KasparovBimodule.zero ℂ B).countablyGenerated))
    have h0 := fredholmIndexWith_indep (fredholmOp (KasparovBimodule.zero ℂ B))
      (fredholmOp_left_compact _) (fredholmOp_right_compact _)
      (kasparov_stabilization (RangeProj.countablyGenerated (KasparovBimodule.zero ℂ B).countablyGenerated))
      W₀
      (kasparov_stabilization (RangeProj.countablyGenerated (KasparovBimodule.zero ℂ B).countablyGenerated))
      W₁
    change fredholmIndex _ _ _ _ _ = 0
    rw [show fredholmIndex _ _ _ _ _ = fredholmIndexWith _ _ _ W₀ W₁ from h0]
    let V0 : AdjointableEquiv B (DirectSumMod B (evenMod (KasparovBimodule.zero ℂ B)) (StdHilbert B)) (StdHilbert B) :=
      { toAdjointable :=
          { toFun := fun p => p.snd
            adjointFun := fun y => (WithCStarModule.equiv Bᵐᵒᵖ _).symm (0, y)
            inner_map_left := fun p q => by
              simp [innerR, WithCStarModule.prod_inner, Subsingleton.elim p.fst 0] }
        adj_comp_self := Adjointable.ext fun p =>
          (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (Subsingleton.elim _ _) rfl)
        self_comp_adj := Adjointable.ext fun _ => rfl }
    let V1 : AdjointableEquiv B (DirectSumMod B (oddMod (KasparovBimodule.zero ℂ B)) (StdHilbert B)) (StdHilbert B) :=
      { toAdjointable :=
          { toFun := fun p => p.snd
            adjointFun := fun y => (WithCStarModule.equiv Bᵐᵒᵖ _).symm (0, y)
            inner_map_left := fun p q => by
              simp [innerR, WithCStarModule.prod_inner, Subsingleton.elim p.fst 0] }
        adj_comp_self := Adjointable.ext fun p =>
          (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (Subsingleton.elim _ _) rfl)
        self_comp_adj := Adjointable.ext fun _ => rfl }
    rw [fredholmIndexWith_indep (fredholmOp (KasparovBimodule.zero ℂ B))
      (fredholmOp_left_compact _) (fredholmOp_right_compact _) W₀ V0 W₁ V1]
    dsimp only [fredholmIndexWith]
    have h1 : V1.toAdjointable.comp ((diagOp (fredholmOp (KasparovBimodule.zero ℂ B)) (Adjointable.id B (StdHilbert B))).comp V0.symm.toAdjointable) =
        Adjointable.id B (StdHilbert B) := Adjointable.ext fun x => by
      change (WithCStarModule.equiv Bᵐᵒᵖ _ ((diagOp (fredholmOp (KasparovBimodule.zero ℂ B))
        (Adjointable.id B (StdHilbert B))).toFun ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (0, x)))).2 = x
      simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
        add_zero, zero_add, Equiv.apply_symm_apply]; rfl
    have hu1 : ∀ (u : unitary (Calkin B (StdHilbert B))) (hu : u.1 = 1),
        (⟨fun _ _ => u.1, by
          constructor
          · exact Matrix.ext fun i j => by
              fin_cases i; fin_cases j
              change ∑ _k : Fin 1, star u.1 * u.1 = 1; simp [hu]
          · exact Matrix.ext fun i j => by
              fin_cases i; fin_cases j
              change ∑ _k : Fin 1, u.1 * star u.1 = 1; simp [hu]⟩ :
          unitary (Mat 1 (Calkin B (StdHilbert B)))) = 1 := fun u hu =>
      Subtype.ext (Matrix.ext fun i j => by
        have hij : i = j := Subsingleton.elim i j; subst hij; simpa using hu)
    let uZ := calkinUnitaryOfFredholm (E := StdHilbert B)
      (V1.toAdjointable.comp ((diagOp (fredholmOp (KasparovBimodule.zero ℂ B)) (Adjointable.id B (StdHilbert B))).comp V0.symm.toAdjointable))
      (by rw [h1, Adjointable.adj_id, show (Adjointable.id B (StdHilbert B)).comp (Adjointable.id B (StdHilbert B)) = Adjointable.id B (StdHilbert B) from rfl, sub_self]; exact (compactClosedStarIdeal B (StdHilbert B)).zero_mem)
      (by rw [h1, Adjointable.adj_id, show (Adjointable.id B (StdHilbert B)).comp (Adjointable.id B (StdHilbert B)) = Adjointable.id B (StdHilbert B) from rfl, sub_self]; exact (compactClosedStarIdeal B (StdHilbert B)).zero_mem)
    have hunit1 : uZ.1 = 1 := by
      change calkinMk B (StdHilbert B) _ = 1
      rw [h1]; exact map_one (calkinMk B (StdHilbert B))
    have hmat1 : mat1Unitary uZ = 1 :=
      Subtype.ext (Matrix.ext fun i j => by
        have hij : i = j := Subsingleton.elim i j; subst hij
        change uZ.1 = (1 : Mat 1 (Calkin B (StdHilbert B))) i i
        rw [hunit1, Matrix.one_apply_eq])
    change (K0.compactEquiv B) ((K1.indexMap _ _ _)
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm (K1Unital.classOf (mat1Unitary uZ)))) = 0
    rw [hmat1, K1Unital.classOf_one, map_zero, map_zero, map_zero]
  map_add' x y := by
    induction x using Quotient.ind; induction y using Quotient.ind
    exact toK0Raw_directSum _ _

end KKToK0

/-! ### Main comparison theorem `KK(ℂ, B) ≃+ K₀(B)` and witnesses -/

section Main

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [IsSigmaUnital B]

/-- Explicit unitary `StdFinite n B ⊕ StdHilbert B ≃ StdHilbert B` shifting indices by `n`. -/
def stdFiniteAddHilbertEquiv (n : ℕ) :
    AdjointableEquiv B (DirectSumMod B (StdFinite n B) (StdHilbert B)) (StdHilbert B) where
  toAdjointable :=
    { toFun := fun p => ⟨fun k =>
        if hk : k < n then (p.fst ⟨k, hk⟩).unop else p.snd.seq (k - n), by
        rw [← summable_nat_add_iff n]
        refine p.snd.summable_inner.congr fun m => ?_
        simp [show ¬ m + n < n by omega]⟩
      adjointFun := fun v => (WithCStarModule.equiv Bᵐᵒᵖ _).symm
        ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm fun i => MulOpposite.op (v.seq i.val),
         ⟨fun m => v.seq (m + n), (summable_nat_add_iff n).mpr v.summable_inner⟩)
      inner_map_left := fun p v => by
        let w : StdHilbert B := ⟨fun k => if hk : k < n then (p.fst ⟨k, hk⟩).unop else p.snd.seq (k - n), by
          rw [← summable_nat_add_iff n]
          exact p.snd.summable_inner.congr fun m => by simp [show ¬ m + n < n by omega]⟩
        have hs := StdHilbert.summable_inner_pair w v
        rw [StdHilbert.innerR_eq, ← hs.sum_add_tsum_nat_add n]
        change (∑ k ∈ Finset.range n, star (w.seq k) * v.seq k) +
            (∑' m : ℕ, star (w.seq (m + n)) * v.seq (m + n)) =
          innerR B p.fst _ + innerR B p.snd _
        congr 1
        · rw [← Fin.sum_univ_eq_sum_range]
          simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.equiv_symm_pi_apply,
            WithCStarModule.inner_def, Finset.unop_sum, MulOpposite.unop_mul,
            MulOpposite.unop_star, MulOpposite.unop_op]
          refine Finset.sum_congr rfl fun i _ => by simp [w, i.isLt]
        · rw [StdHilbert.innerR_eq]
          refine tsum_congr fun m => by simp [w, show ¬ m + n < n by omega] }
  adj_comp_self := Adjointable.ext fun p =>
    (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
      ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun i => by
        simp [i.isLt]))
      (StdHilbert.ext fun m => by
        simp [show ¬ m + n < n by omega]))
  self_comp_adj := Adjointable.ext fun v => StdHilbert.ext fun k => by
    by_cases hk : k < n
    · simp [hk]
    · simp [hk, Nat.sub_add_cancel (Nat.le_of_not_lt hk)]

private lemma isStarProjection_mat1 {R : Type v} [Ring R] [StarRing R] {r : R}
    (hr : IsStarProjection r) :
    IsStarProjection (Matrix.of fun (_ _ : Fin 1) => r) :=
  ⟨Matrix.ext fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      exact hr.isIdempotentElem.eq,
   Matrix.ext fun i j => by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      exact hr.isSelfAdjoint.star_eq⟩

private lemma unitizationMatAction_apply_coord (n : ℕ) (M : Mat n (Unitization ℂ B))
    (v : StdFinite n B) (i : Fin n) :
    MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ) (unitizationMatAction n M v)) i) =
      ∑ j : Fin n, ((M i j).fst • (v j).unop + (M i j).snd * (v j).unop) := by
  change MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ))
    ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm _) i) = _
  rw [Equiv.apply_symm_apply]; rfl

private lemma cstarMatrixToAdjointable_apply_coord (n : ℕ) (M : Mat n B)
    (v : StdFinite n B) (i : Fin n) :
    MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)
      (cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix M) v)) i) =
      ∑ j : Fin n, M i j * (v j).unop := by
  change MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ))
    ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm _) i) = _
  rw [Equiv.apply_symm_apply]; rfl

private def cornerMat {R : Type v} [Zero R] (n : ℕ) (hn_pos : 0 < n) (z : R) : Mat n R :=
  fun a b => if a = ⟨0, hn_pos⟩ ∧ b = ⟨0, hn_pos⟩ then z else 0

private lemma cornerMat_smul {R : Type v} [Semiring R] [Module ℂ R] (n : ℕ) (hn_pos : 0 < n) (c : ℂ) (z : R) :
    cornerMat n hn_pos (c • z) = c • cornerMat n hn_pos z :=
  Matrix.ext fun a b => by by_cases h : a = ⟨0, hn_pos⟩ ∧ b = ⟨0, hn_pos⟩ <;> simp [cornerMat, h]

private lemma cornerMat_zero {R : Type v} [Zero R] (n : ℕ) (hn_pos : 0 < n) :
    cornerMat n hn_pos (0 : R) = 0 :=
  Matrix.ext fun a b => by simp [cornerMat]

private lemma cornerMat_add {R : Type v} [AddZeroClass R] (n : ℕ) (hn_pos : 0 < n) (x y : R) :
    cornerMat n hn_pos (x + y) = cornerMat n hn_pos x + cornerMat n hn_pos y :=
  Matrix.ext fun a b => by by_cases h : a = ⟨0, hn_pos⟩ ∧ b = ⟨0, hn_pos⟩ <;> simp [cornerMat, h]

private lemma cornerMat_mul {R : Type v} [Semiring R] (n : ℕ) (hn_pos : 0 < n) (x y : R) :
    cornerMat n hn_pos (x * y) = cornerMat n hn_pos x * cornerMat n hn_pos y :=
  Matrix.ext fun a b => by
    simp only [Matrix.mul_apply, cornerMat]
    by_cases h : a = ⟨0, hn_pos⟩ ∧ b = ⟨0, hn_pos⟩
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
      · simp
      · intro k _ hk; simp [hk]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    · rw [if_neg h]; symm
      exact Finset.sum_eq_zero fun k _ => by
        by_cases h1 : a = ⟨0, hn_pos⟩ ∧ k = ⟨0, hn_pos⟩ <;>
        by_cases h2 : k = ⟨0, hn_pos⟩ ∧ b = ⟨0, hn_pos⟩ <;>
        simp_all

private lemma cornerMat_star {R : Type v} [AddMonoid R] [StarAddMonoid R] (n : ℕ) (hn_pos : 0 < n) (z : R) :
    cornerMat n hn_pos (star z) = star (cornerMat n hn_pos z) :=
  Matrix.ext fun a b => by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, cornerMat]
    by_cases ha : a = ⟨0, hn_pos⟩ <;> by_cases hb : b = ⟨0, hn_pos⟩ <;> simp [ha, hb, star_zero]

private noncomputable def stdFinIncl (n : ℕ) :
    Adjointable B (StdFinite n B) (StdFinite n B) →⋆ₙₐ[ℂ]
      Adjointable B (StdHilbert B) (StdHilbert B) :=
  let Ψ := stdFiniteAddHilbertEquiv (B := B) n
  { toFun := fun T => Ψ.toAdjointable.comp ((diagOp T 0).comp Ψ.symm.toAdjointable)
    map_smul' := fun c T => Adjointable.ext fun x => by
      change Ψ (diagOp (c • T) 0 (Ψ.symm x)) = c • Ψ (diagOp T 0 (Ψ.symm x))
      rw [← Ψ.toAdjointable.map_smul]
      exact congrArg Ψ.toAdjointable (directSum_ext (B := B) (E₁ := StdFinite n B) (E₂ := StdHilbert B)
        (by rw [diagOp_fst_val (c • T) 0 (Ψ.symm x)]
            change (c • T) (Ψ.symm x).1 = c • ((diagOp T 0).toFun (Ψ.symm x)).1
            rw [diagOp_fst_val T 0 (Ψ.symm x)]; rfl)
        (by rw [diagOp_snd_val (c • T) 0 (Ψ.symm x)]
            change (0 : StdHilbert B) = c • ((diagOp T 0).toFun (Ψ.symm x)).2
            rw [diagOp_snd_val T 0 (Ψ.symm x)]; simp))
    map_zero' := Adjointable.ext fun x => by
      simp only [Adjointable.comp_apply, Adjointable.zero_apply]
      change Ψ (diagOp 0 0 (Ψ.symm x)) = 0; rw [diagOp_zero]; exact Ψ.toAdjointable.map_zero
    map_add' := fun T₁ T₂ => Adjointable.ext fun x => by
      change Ψ (diagOp (T₁ + T₂) 0 (Ψ.symm x)) =
        Ψ (diagOp T₁ 0 (Ψ.symm x)) + Ψ (diagOp T₂ 0 (Ψ.symm x))
      rw [← Ψ.toAdjointable.map_add]
      exact congrArg Ψ.toAdjointable (directSum_ext (B := B) (E₁ := StdFinite n B) (E₂ := StdHilbert B)
        (by rw [diagOp_fst_val (T₁ + T₂) 0 (Ψ.symm x)]
            change (T₁ + T₂) (Ψ.symm x).1 =
              ((diagOp T₁ 0).toFun (Ψ.symm x)).1 + ((diagOp T₂ 0).toFun (Ψ.symm x)).1
            rw [diagOp_fst_val T₁ 0 (Ψ.symm x), diagOp_fst_val T₂ 0 (Ψ.symm x)]; rfl)
        (by rw [diagOp_snd_val (T₁ + T₂) 0 (Ψ.symm x)]
            change (0 : StdHilbert B) =
              ((diagOp T₁ 0).toFun (Ψ.symm x)).2 + ((diagOp T₂ 0).toFun (Ψ.symm x)).2
            rw [diagOp_snd_val T₁ 0 (Ψ.symm x), diagOp_snd_val T₂ 0 (Ψ.symm x)]; simp))
    map_mul' := fun T₁ T₂ => Adjointable.ext fun x => by
      change Ψ (diagOp (T₁.comp T₂) 0 (Ψ.symm x)) =
        Ψ (diagOp T₁ 0 (Ψ.symm (Ψ (diagOp T₂ 0 (Ψ.symm x)))))
      rw [Ψ.left_inv]
      exact congrArg Ψ.toAdjointable (directSum_ext
        (by rw [diagOp_fst_val, diagOp_fst_val, diagOp_fst_val]; rfl)
        (by rw [diagOp_snd_val, diagOp_snd_val]; simp))
    map_star' := fun T => Adjointable.ext fun x => by
      change Ψ (diagOp T.adj 0 (Ψ.symm x)) =
        (Ψ.toAdjointable.comp ((diagOp T 0).comp Ψ.symm.toAdjointable)).adj x
      rw [Adjointable.adj_comp, Adjointable.adj_comp, diagOp_adj]; rfl }

private noncomputable def stdHilbertTailProj (n : ℕ) :
    Adjointable B (StdHilbert B) (StdHilbert B) :=
  let Ψ := stdFiniteAddHilbertEquiv (B := B) n
  Ψ.toAdjointable.comp ((diagOp 0 (Adjointable.id B (StdHilbert B))).comp Ψ.symm.toAdjointable)

private lemma stdFinIncl_mem_compact (n : ℕ) (M : Mat n B) :
    stdFinIncl (B := B) n (cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix M)) ∈
      compactClosedStarIdeal B (StdHilbert B) :=
  comp_compact_comp_r (F := DirectSumMod B (StdFinite n B) (StdHilbert B)) (G := StdHilbert B)
    (stdFiniteAddHilbertEquiv (B := B) n).toAdjointable
    (stdFiniteAddHilbertEquiv (B := B) n).symm.toAdjointable
    (diagOp_mem_compact (cstarMatrixToAdjointable_mem_compact B n (CStarMatrix.ofMatrix M))
      (compactClosedStarIdeal B (StdHilbert B)).zero_mem)

private lemma stdFinIncl_sub_snd (n : ℕ) (r : Mat n (Unitization ℂ B)) :
    let ιn := stdFinIncl (B := B) n
    let sB := unitizationScalarHom B
    ιn (cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix (fun i j => (r i j).snd))) =
      ιn (unitizationMatAction n r) - ιn (unitizationMatAction n (mapMat n sB r)) := by
  intro ιn sB
  rw [← map_sub ιn]
  congr 1; exact Adjointable.ext fun v =>
    (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective (funext fun k => by
      apply MulOpposite.unop_injective
      have hL := cstarMatrixToAdjointable_apply_coord n (fun i j => (r i j).snd) v k
      have hR1 := unitizationMatAction_apply_coord n r v k
      have hR2 := unitizationMatAction_apply_coord n (mapMat n sB r) v k
      refine hL.trans ((?_ : _ = _).trans (congrArg₂ (· - ·) hR1 hR2).symm)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      generalize hz : r k j = z
      cases z using Unitization.ind with
      | inl_add_inr c a =>
        simp [hz, sB, mapMat_apply, unitizationScalarHom_apply,
          Unitization.fst_inl, Unitization.fst_inr, Unitization.snd_inl, Unitization.snd_inr])

private noncomputable def diffK0CornerHom (n : ℕ) (hn_pos : 0 < n) :
    Unitization ℂ B →⋆ₙₐ[ℂ] DoubleAlg (idealEmbedding_compactIncl (B := B) (E := StdHilbert B)) :=
  let ιn := stdFinIncl (B := B) n
  let sB := unitizationScalarHom B
  let act := unitizationMatAction (B := B) n
  { toFun := fun z =>
      ⟨(ιn (act (cornerMat n hn_pos z)), ιn (act (cornerMat n hn_pos (sB z)))),
       ⟨⟨ιn (cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix (cornerMat n hn_pos z.snd))),
          stdFinIncl_mem_compact n _⟩, by
        have h := stdFinIncl_sub_snd (B := B) n (cornerMat n hn_pos z)
        have h1 : (fun i j : Fin n => (cornerMat n hn_pos z i j).snd) = cornerMat n hn_pos z.snd :=
          Matrix.ext fun i j => by by_cases hij : i = ⟨0, hn_pos⟩ ∧ j = ⟨0, hn_pos⟩ <;> simp [cornerMat, hij]
        have h2 : mapMat n sB (cornerMat n hn_pos z) = cornerMat n hn_pos (sB z) :=
          Matrix.ext fun i j => by by_cases hij : i = ⟨0, hn_pos⟩ ∧ j = ⟨0, hn_pos⟩ <;> simp [mapMat_apply, cornerMat, hij, map_zero]
        change ιn (cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix (cornerMat n hn_pos z.snd))) = _
        rw [← h1, h, h2]⟩⟩
    map_smul' := fun c z => Subtype.ext (Prod.ext
      (by change ιn (act (cornerMat n hn_pos (c • z))) = c • ιn (act (cornerMat n hn_pos z))
          rw [cornerMat_smul, map_smul act, map_smul ιn])
      (by change ιn (act (cornerMat n hn_pos (sB (c • z)))) = c • ιn (act (cornerMat n hn_pos (sB z)))
          rw [map_smul sB, cornerMat_smul, map_smul act, map_smul ιn]))
    map_zero' := Subtype.ext (Prod.ext
      (by change ιn (act (cornerMat n hn_pos (0 : Unitization ℂ B))) = 0
          rw [cornerMat_zero, map_zero act, map_zero ιn])
      (by change ιn (act (cornerMat n hn_pos (sB 0))) = 0
          rw [map_zero sB, cornerMat_zero, map_zero act, map_zero ιn]))
    map_add' := fun x y => Subtype.ext (Prod.ext
      (by change ιn (act (cornerMat n hn_pos (x + y))) =
            ιn (act (cornerMat n hn_pos x)) + ιn (act (cornerMat n hn_pos y))
          rw [cornerMat_add, map_add act, map_add ιn])
      (by change ιn (act (cornerMat n hn_pos (sB (x + y)))) =
            ιn (act (cornerMat n hn_pos (sB x))) + ιn (act (cornerMat n hn_pos (sB y)))
          rw [map_add sB, cornerMat_add, map_add act, map_add ιn]))
    map_mul' := fun x y => Subtype.ext (Prod.ext
      (by change ιn (act (cornerMat n hn_pos (x * y))) =
            ιn (act (cornerMat n hn_pos x)) * ιn (act (cornerMat n hn_pos y))
          rw [cornerMat_mul, map_mul act, map_mul ιn])
      (by change ιn (act (cornerMat n hn_pos (sB (x * y)))) =
            ιn (act (cornerMat n hn_pos (sB x))) * ιn (act (cornerMat n hn_pos (sB y)))
          rw [map_mul sB, cornerMat_mul, map_mul act, map_mul ιn]))
    map_star' := fun z => Subtype.ext (Prod.ext
      (by change ιn (act (cornerMat n hn_pos (star z))) =
            star (ιn (act (cornerMat n hn_pos z)))
          rw [cornerMat_star, map_star act, map_star ιn])
      (by change ιn (act (cornerMat n hn_pos (sB (star z)))) =
            star (ιn (act (cornerMat n hn_pos (sB z))))
          rw [map_star sB, cornerMat_star, map_star act, map_star ιn])) }

private lemma diffK0_add_orth
    {E_D A : DoubleAlg (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))}
    (hED_proj : IsStarProjection E_D)
    (hAproj : IsStarProjection A)
    (hAE : A * E_D = 0)
    (hEA : E_D * A = 0) :
    let DK := DoubleAlg (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
    K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => A + E_D)
      (isStarProjection_mat1
        ⟨show (A + E_D) * (A + E_D) = A + E_D by
            rw [mul_add, add_mul, add_mul, hAproj.isIdempotentElem.eq, hED_proj.isIdempotentElem.eq,
              hAE, hEA, add_zero, zero_add],
         show star (A + E_D) = A + E_D by
            rw [star_add, hAproj.isSelfAdjoint.star_eq, hED_proj.isSelfAdjoint.star_eq]⟩) =
    K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => A) (isStarProjection_mat1 hAproj) +
    K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => E_D) (isStarProjection_mat1 hED_proj) := by
  intro DK
  have hE1 : (1 - E_D) * E_D = 0 := by
    rw [sub_mul, one_mul, hED_proj.isIdempotentElem.eq, sub_self]
  have hE2 : E_D * (1 - E_D) = 0 := by
    rw [mul_sub, mul_one, hED_proj.isIdempotentElem.eq, sub_self]
  let S2 : Mat 2 DK := Matrix.of ![![1 - E_D, E_D], ![E_D, 1 - E_D]]
  have hsw_sa : star S2 = S2 := Matrix.ext fun i j => by
    change star (S2 j i) = S2 i j
    fin_cases i <;> fin_cases j <;>
      simp [S2, hED_proj.isSelfAdjoint.star_eq, hED_proj.one_sub.isSelfAdjoint.star_eq]
  have hsw_sq : S2 * S2 = 1 := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [S2, hED_proj.isIdempotentElem.eq, hED_proj.one_sub.isIdempotentElem.eq, hE1, hE2]
  let sw : unitary (Mat 2 DK) :=
    ⟨S2, ⟨by change star S2 * S2 = 1; rw [hsw_sa]; exact hsw_sq,
          by change S2 * star S2 = 1; rw [hsw_sa]; exact hsw_sq⟩⟩
  have hconj : sw.1 * diagSum (Matrix.of fun (_ _ : Fin 1) => A + E_D) (0 : Mat 1 DK) * star sw.1 =
      diagSum (Matrix.of fun (_ _ : Fin 1) => A) (Matrix.of fun (_ _ : Fin 1) => E_D) := by
    have hA1 : (1 - E_D) * (A + E_D) = A := by
      rw [mul_add, sub_mul, one_mul, hEA, sub_zero, hE1, add_zero]
    have hEadd : E_D * (A + E_D) = E_D := by
      rw [mul_add, hEA, zero_add, hED_proj.isIdempotentElem.eq]
    have hds0 : diagSum (Matrix.of fun (_ _ : Fin 1) => A + E_D) (0 : Mat 1 DK) =
        Matrix.of ![![A + E_D, 0], ![0, 0]] := Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> rfl
    have hds1 : diagSum (Matrix.of fun (_ _ : Fin 1) => A) (Matrix.of fun (_ _ : Fin 1) => E_D) =
        Matrix.of ![![A, 0], ![0, E_D]] := Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> rfl
    have hswM : sw.1 * diagSum (Matrix.of fun (_ _ : Fin 1) => A + E_D) (0 : Mat 1 DK) =
        Matrix.of ![![A, 0], ![E_D, 0]] := by
      rw [hds0]; refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [sw, S2, hA1, hEadd]
    rw [hds1]; refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two, hswM, show star sw.1 = S2 from hsw_sa]
    have hA1' : A * (1 - E_D) = A := by rw [mul_sub, mul_one, hAE, sub_zero]
    fin_cases i <;> fin_cases j <;>
      simp [S2, hA1', hAE, hE2, hED_proj.isIdempotentElem.eq]
  have hAE_proj : IsStarProjection (A + E_D) :=
    ⟨show (A + E_D) * (A + E_D) = A + E_D by
        rw [mul_add, add_mul, add_mul, hAproj.isIdempotentElem.eq, hED_proj.isIdempotentElem.eq,
          hAE, hEA, add_zero, zero_add],
     show star (A + E_D) = A + E_D by
        rw [star_add, hAproj.isSelfAdjoint.star_eq, hED_proj.isSelfAdjoint.star_eq]⟩
  have hdiag0 := K0Unital.classOf_diagSum_zero_right 1
    (Matrix.of fun (_ _ : Fin 1) => A + E_D) (isStarProjection_mat1 hAE_proj)
  have hu := congrArg K0Unital.of (Quotient.sound (ProjZeroEq.of_mvNEq
    (isStarProjection_diagSum (isStarProjection_mat1 hAE_proj) (IsStarProjection.zero _))
    (isStarProjection_diagSum (isStarProjection_mat1 hAproj) (isStarProjection_mat1 hED_proj))
    (UnitaryEq.mvNEq (isStarProjection_diagSum (isStarProjection_mat1 hAE_proj) (IsStarProjection.zero _)) ⟨sw, hconj⟩)))
  exact (hdiag0.symm.trans hu).trans (K0Unital.classOf_diagSum _ _ _ _)

private def munitMat {R : Type v} [Zero R] [One R] (n : ℕ) (i j : Fin n) : Mat n R :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

private lemma sum_munitMat_corner_munitMat {R : Type v} [Semiring R] [StarRing R]
    (n : ℕ) (hn_pos : 0 < n) (M : Mat n R) :
    ∑ i : Fin n, ∑ j : Fin n,
      munitMat (R := R) n i ⟨0, hn_pos⟩ * cornerMat n hn_pos (M i j) *
        star (munitMat (R := R) n j ⟨0, hn_pos⟩) = M := by
  have hterm : ∀ (i j a b : Fin n),
      (munitMat (R := R) n i ⟨0, hn_pos⟩ * cornerMat n hn_pos (M i j) *
        star (munitMat (R := R) n j ⟨0, hn_pos⟩)) a b =
      if a = i ∧ b = j then M i j else 0 := fun i j a b => by
    have hL : ∀ k : Fin n,
        (munitMat (R := R) n i ⟨0, hn_pos⟩ * cornerMat n hn_pos (M i j)) a k =
        if a = i ∧ k = ⟨0, hn_pos⟩ then M i j else 0 := fun k => by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hn_pos⟩]
      · by_cases ha : a = i <;> by_cases hk : k = ⟨0, hn_pos⟩ <;> simp [munitMat, cornerMat, ha, hk]
      · intro l _ hl; simp [munitMat, cornerMat, hl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hn_pos⟩]
    · rw [hL]
      change (if a = i ∧ (⟨0, hn_pos⟩ : Fin n) = ⟨0, hn_pos⟩ then M i j else 0) *
        star (munitMat (R := R) n j ⟨0, hn_pos⟩ b ⟨0, hn_pos⟩) = _
      by_cases ha : a = i <;> by_cases hb : b = j <;> simp [munitMat, ha, hb, star_one, star_zero]
    · intro k _ hk; rw [hL]; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.sum_apply, hterm]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma star_munitMat_mul_munitMat {R : Type v} [Semiring R] [StarRing R]
    (n : ℕ) (hn_pos : 0 < n) (i j : Fin n) :
    star (munitMat (R := R) n i ⟨0, hn_pos⟩) * munitMat (R := R) n j ⟨0, hn_pos⟩ =
      if i = j then cornerMat n hn_pos (1 : R) else 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  have hent : ∀ k : Fin n,
      (star (munitMat (R := R) n i ⟨0, hn_pos⟩)) a k * munitMat (R := R) n j ⟨0, hn_pos⟩ k b =
      if k = i ∧ a = ⟨0, hn_pos⟩ ∧ k = j ∧ b = ⟨0, hn_pos⟩ then 1 else 0 := fun k => by
    change star (munitMat (R := R) n i ⟨0, hn_pos⟩ k a) * munitMat (R := R) n j ⟨0, hn_pos⟩ k b = _
    by_cases h1 : k = i <;> by_cases h2 : a = ⟨0, hn_pos⟩ <;>
    by_cases h3 : k = j <;> by_cases h4 : b = ⟨0, hn_pos⟩ <;>
      simp [munitMat, h1, h2, h3, h4, star_one, star_zero]
    by_cases hji : j = i <;> simp [hji, star_one, star_zero]
  simp_rw [hent]
  by_cases hij : i = j
  · subst hij
    by_cases h : a = ⟨0, hn_pos⟩ ∧ b = ⟨0, hn_pos⟩
    · rcases h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single i]
      · simp [cornerMat]
      · intro k _ hk; simp [hk]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · simp only [↓reduceIte, cornerMat, h]
      exact Finset.sum_eq_zero fun k _ => by
        by_cases ha : a = ⟨0, hn_pos⟩ <;> by_cases hb : b = ⟨0, hn_pos⟩ <;> simp_all
  · simp only [hij, ↓reduceIte, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases h1 : k = i <;> simp_all

private lemma k0_classOf_split_unitization_hom {DK : Type v}
    [CStarAlgebra DK] [PartialOrder DK] [StarOrderedRing DK]
    (n : ℕ)
    (g : Unitization ℂ B →⋆ₙₐ[ℂ] DK)
    (g' : Unitization ℂ B →⋆ₐ[ℂ] DK)
    (hu0_proj : IsStarProjection (g 1))
    (hu0_mul_g : ∀ z, g 1 * g z = g z)
    (hg_mul_u0 : ∀ z, g z * g 1 = g z)
    (hg'_eq : ∀ z : Unitization ℂ B, g' z = g z + z.fst • (1 - g 1))
    (r : Mat n (Unitization ℂ B)) (hr : IsStarProjection r) :
    let u0 := g 1
    let hSc : Unitization ℂ B →⋆ₙₐ[ℂ] DK :=
      { toFun := fun z => z.fst • (1 - u0)
        map_smul' := fun c z => by simp [smul_smul]
        map_zero' := by simp
        map_add' := fun x y => by simp [add_smul]
        map_mul' := fun x y => by
          change (x.fst * y.fst) • (1 - u0) = (x.fst • (1 - u0)) * (y.fst • (1 - u0))
          rw [smul_mul_smul_comm, hu0_proj.one_sub.isIdempotentElem.eq]
        map_star' := fun z => by
          change star z.fst • (1 - u0) = star (z.fst • (1 - u0))
          rw [star_smul, hu0_proj.one_sub.isSelfAdjoint.star_eq] }
    K0Unital.classOf (mapMat n g' r) (IsStarProjection.map hr (mapMat n g')) =
    K0Unital.classOf (mapMatNU n g r)
      ⟨show mapMatNU n g r * mapMatNU n g r = mapMatNU n g r by
          rw [← map_mul, hr.isIdempotentElem.eq],
       show star (mapMatNU n g r) = mapMatNU n g r by
          rw [← map_star, hr.isSelfAdjoint.star_eq]⟩ +
    K0Unital.classOf (mapMatNU n hSc (mapMat n (unitizationScalarHom B) r))
      ⟨show mapMatNU n hSc (mapMat n (unitizationScalarHom B) r) *
          mapMatNU n hSc (mapMat n (unitizationScalarHom B) r) =
          mapMatNU n hSc (mapMat n (unitizationScalarHom B) r) by
          rw [← map_mul, ← map_mul, hr.isIdempotentElem.eq],
       show star (mapMatNU n hSc (mapMat n (unitizationScalarHom B) r)) =
          mapMatNU n hSc (mapMat n (unitizationScalarHom B) r) by
          rw [← map_star, ← map_star, hr.isSelfAdjoint.star_eq]⟩ := by
  intro u0 hSc
  let Du : Mat n DK := Matrix.of fun i j => if i = j then u0 else 0
  let Dv : Mat n DK := Matrix.of fun i j => if i = j then 1 - u0 else 0
  have hDu_sa : star Du = Du := Matrix.ext fun i j => by
    change star (Du j i) = Du i j
    by_cases h : i = j
    · subst h; simp only [Du, Matrix.of_apply, ↓reduceIte]; exact hu0_proj.isSelfAdjoint.star_eq
    · simp only [Du, Matrix.of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  have hDv_sa : star Dv = Dv := Matrix.ext fun i j => by
    change star (Dv j i) = Dv i j
    by_cases h : i = j
    · subst h; simp only [Dv, Matrix.of_apply, ↓reduceIte]; exact hu0_proj.one_sub.isSelfAdjoint.star_eq
    · simp only [Dv, Matrix.of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  have hDu_sq : Du * Du = Du := Matrix.ext fun i j => by
    have h0 : u0 * u0 = u0 := hu0_proj.isIdempotentElem.eq
    rw [Matrix.mul_apply]; simp only [Du, Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0]
  have hDv_sq : Dv * Dv = Dv := Matrix.ext fun i j => by
    have h0 : (1 - u0) * (1 - u0) = 1 - u0 := hu0_proj.one_sub.isIdempotentElem.eq
    rw [Matrix.mul_apply]; simp only [Dv, Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0]
  have hDuDv : Du * Dv = 0 := Matrix.ext fun i j => by
    have h0 : u0 * (1 - u0) = 0 := by rw [mul_sub, mul_one, hu0_proj.isIdempotentElem.eq, sub_self]
    rw [Matrix.mul_apply]; simp only [Du, Dv, Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0, ite_self, Finset.sum_const_zero,
      Matrix.zero_apply]
  have hDvDu : Dv * Du = 0 := Matrix.ext fun i j => by
    have h0 : (1 - u0) * u0 = 0 := by rw [sub_mul, one_mul, hu0_proj.isIdempotentElem.eq, sub_self]
    rw [Matrix.mul_apply]; simp only [Du, Dv, Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0, ite_self, Finset.sum_const_zero,
      Matrix.zero_apply]
  have hDuDv_sum : Du + Dv = 1 := Matrix.ext fun i j => by
    by_cases h : i = j
    · subst h; simp only [Matrix.add_apply, Du, Dv, Matrix.of_apply, ↓reduceIte, Matrix.one_apply,
        add_sub_cancel]
    · simp only [Matrix.add_apply, Du, Dv, Matrix.of_apply, ite_eq_right h, Matrix.one_apply, add_zero]
  let Wblk : Mat (n + n) DK := (Matrix.fromBlocks Du Dv Dv Du).reindex finSumFinEquiv finSumFinEquiv
  have hWblk_sa : star Wblk = Wblk := Matrix.ext fun i j => by
    change star (Wblk j i) = Wblk i j
    simp only [Wblk, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp [Matrix.fromBlocks, show ∀ a b, star (Du b a) = Du a b from fun a b => congrFun (congrFun hDu_sa a) b,
        show ∀ a b, star (Dv b a) = Dv a b from fun a b => congrFun (congrFun hDv_sa a) b]
  have hWblk_sq : Wblk * Wblk = 1 := by
    have hb : Matrix.fromBlocks Du Dv Dv Du * Matrix.fromBlocks Du Dv Dv Du = 1 := by
      rw [Matrix.fromBlocks_multiply, hDu_sq, hDv_sq, hDuDv, hDvDu, add_zero, hDuDv_sum,
        show Dv + Du = 1 by rw [add_comm]; exact hDuDv_sum, Matrix.fromBlocks_one]
    calc Wblk * Wblk
        = (Matrix.fromBlocks Du Dv Dv Du * Matrix.fromBlocks Du Dv Dv Du).reindex finSumFinEquiv finSumFinEquiv := by
          simp [Wblk, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) DK).reindex finSumFinEquiv finSumFinEquiv := by rw [hb]
      _ = 1 := Matrix.ext fun i j => by simp [Matrix.reindex_apply, Matrix.one_apply]
  let w_sw : unitary (Mat (n + n) DK) :=
    ⟨Wblk, ⟨by change star Wblk * Wblk = 1; rw [hWblk_sa]; exact hWblk_sq,
            by change Wblk * star Wblk = 1; rw [hWblk_sa]; exact hWblk_sq⟩⟩
  let Mg := mapMatNU n g r
  let Ms := mapMatNU n hSc (mapMat n (unitizationScalarHom B) r)
  have hSc_app : ∀ z : Unitization ℂ B, hSc z = z.toProd.1 • (1 - u0) := fun _ => rfl
  have hDuMg : Du * Mg = Mg := Matrix.ext fun i j => by
    rw [Matrix.mul_apply]; simp only [Du, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Mg, mapMatNU_apply]
    exact hu0_mul_g _
  have hMgDu : Mg * Du = Mg := Matrix.ext fun i j => by
    rw [Matrix.mul_apply]; simp only [Du, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Mg, mapMatNU_apply]
    exact hg_mul_u0 _
  have hDvMg : Dv * Mg = 0 := Matrix.ext fun i j => by
    have h0 : ∀ z, (1 - u0) * g z = 0 := fun z => by rw [sub_mul, one_mul, hu0_mul_g, sub_self]
    rw [Matrix.mul_apply]; simp only [Dv, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Mg, mapMatNU_apply, h0, Matrix.zero_apply]
  have hDuMs : Du * Ms = 0 := Matrix.ext fun i j => by
    have h0 : ∀ c : ℂ, u0 * (c • (1 - u0)) = 0 := fun c => by
      rw [mul_smul_comm, mul_sub, mul_one, hu0_proj.isIdempotentElem.eq, sub_self, smul_zero]
    rw [Matrix.mul_apply]; simp only [Du, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Ms, mapMatNU_apply, hSc_app, h0,
      Matrix.zero_apply]
  have hDvMs : Dv * Ms = Ms := Matrix.ext fun i j => by
    have h0 : ∀ c : ℂ, (1 - u0) * (c • (1 - u0)) = c • (1 - u0) := fun c => by
      rw [mul_smul_comm, hu0_proj.one_sub.isIdempotentElem.eq]
    rw [Matrix.mul_apply]; simp only [Dv, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Ms, mapMatNU_apply, hSc_app, h0]
  have hMsDv : Ms * Dv = Ms := Matrix.ext fun i j => by
    have h0 : ∀ c : ℂ, (c • (1 - u0)) * (1 - u0) = c • (1 - u0) := fun c => by
      rw [smul_mul_assoc, hu0_proj.one_sub.isIdempotentElem.eq]
    rw [Matrix.mul_apply]; simp only [Dv, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Ms, mapMatNU_apply, hSc_app, h0]
  have hMgDv : Mg * Dv = 0 := Matrix.ext fun i j => by
    have h0 : ∀ z, g z * (1 - u0) = 0 := fun z => by rw [mul_sub, mul_one, hg_mul_u0, sub_self]
    rw [Matrix.mul_apply]; simp only [Dv, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Mg, mapMatNU_apply, h0, Matrix.zero_apply]
  have hMsDu : Ms * Du = 0 := Matrix.ext fun i j => by
    have h0 : ∀ c : ℂ, (c • (1 - u0)) * u0 = 0 := fun c => by
      rw [smul_mul_assoc, sub_mul, one_mul, hu0_proj.isIdempotentElem.eq, sub_self, smul_zero]
    rw [Matrix.mul_apply]; simp only [Du, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Ms, mapMatNU_apply, hSc_app, h0,
      Matrix.zero_apply]
  have heq_r : mapMat n g' r = Mg + Ms :=
    Matrix.ext fun i j => by
      change g' (r i j) = g (r i j) + (unitizationScalarHom B (r i j)).fst • (1 - u0)
      rw [hg'_eq]; simp [unitizationScalarHom_apply, u0]
  have hconj : w_sw.1 * diagSum (mapMat n g' r) (0 : Mat n DK) * star w_sw.1 =
      diagSum Mg Ms := by
    have hb : Matrix.fromBlocks Du Dv Dv Du * Matrix.fromBlocks (Mg + Ms) 0 0 0 *
        Matrix.fromBlocks Du Dv Dv Du = Matrix.fromBlocks Mg 0 0 Ms := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [mul_add, add_mul, hDuMg, hDuMs, hDvMg, hDvMs, hMgDu, hMgDv, hMsDu, hMsDv]
    rw [heq_r, show star w_sw.1 = Wblk from hWblk_sa]
    calc (Matrix.fromBlocks Du Dv Dv Du).reindex finSumFinEquiv finSumFinEquiv *
          (Matrix.fromBlocks (Mg + Ms) 0 0 0).reindex finSumFinEquiv finSumFinEquiv *
          (Matrix.fromBlocks Du Dv Dv Du).reindex finSumFinEquiv finSumFinEquiv
        = (Matrix.fromBlocks Du Dv Dv Du * Matrix.fromBlocks (Mg + Ms) 0 0 0 *
            Matrix.fromBlocks Du Dv Dv Du).reindex finSumFinEquiv finSumFinEquiv := by
          symm; simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = (Matrix.fromBlocks Mg 0 0 Ms).reindex finSumFinEquiv finSumFinEquiv := by rw [hb]
  have hMg_proj : IsStarProjection Mg :=
    ⟨show Mg * Mg = Mg by rw [← map_mul, hr.isIdempotentElem.eq],
     show star Mg = Mg by rw [← map_star, hr.isSelfAdjoint.star_eq]⟩
  have hMs_proj : IsStarProjection Ms :=
    ⟨show Ms * Ms = Ms by rw [← map_mul, ← map_mul, hr.isIdempotentElem.eq],
     show star Ms = Ms by rw [← map_star, ← map_star, hr.isSelfAdjoint.star_eq]⟩
  have h1 := K0Unital.classOf_diagSum_zero_right n (mapMat n g' r) (IsStarProjection.map hr (mapMat n g'))
  have h2 := congrArg K0Unital.of (Quotient.sound (ProjZeroEq.of_mvNEq
    (isStarProjection_diagSum (IsStarProjection.map hr (mapMat n g')) (IsStarProjection.zero _))
    (isStarProjection_diagSum hMg_proj hMs_proj)
    (UnitaryEq.mvNEq (isStarProjection_diagSum (IsStarProjection.map hr (mapMat n g')) (IsStarProjection.zero _))
      ⟨w_sw, hconj⟩)))
  exact (h1.symm.trans h2).trans (K0Unital.classOf_diagSum Mg hMg_proj Ms hMs_proj)

private lemma diffK0_u_orth (n : ℕ) (hn_pos : 0 < n) (i j : Fin n) :
    let ιn := stdFinIncl (B := B) n
    let hK := idealEmbedding_compactIncl (B := B) (E := StdHilbert B)
    let DK := DoubleAlg hK
    let u_vec (k : Fin n) : DK :=
      ⟨(ιn (unitizationMatAction n (munitMat n k ⟨0, hn_pos⟩)),
        ιn (unitizationMatAction n (munitMat n k ⟨0, hn_pos⟩))), ⟨0, by simp⟩⟩
    star (u_vec i) * u_vec j = if i = j then diffK0CornerHom (B := B) n hn_pos 1 else 0 := by
  intro ιn hK DK u_vec
  have hm := star_munitMat_mul_munitMat (R := Unitization ℂ B) n hn_pos i j
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · by_cases hij : i = j
    · subst hij
      refine Eq.trans ?_ (congrArg (fun x : DK => x.1.1) (if_pos rfl)).symm
      change star (ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩))) *
          ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩)) = _
      rw [← map_star ιn, ← map_star (unitizationMatAction n),
          ← map_mul ιn, ← map_mul (unitizationMatAction n), hm, if_pos rfl]
      rfl
    · refine Eq.trans ?_ (congrArg (fun x : DK => x.1.1) (if_neg hij)).symm
      change star (ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩))) *
          ιn (unitizationMatAction n (munitMat n j ⟨0, hn_pos⟩)) = _
      rw [← map_star ιn, ← map_star (unitizationMatAction n),
          ← map_mul ιn, ← map_mul (unitizationMatAction n), hm, if_neg hij,
          map_zero (unitizationMatAction n), map_zero ιn]
      exact (congrArg Prod.fst DoubleAlg.coe_zero).symm
  · by_cases hij : i = j
    · subst hij
      refine Eq.trans ?_ (congrArg (fun x : DK => x.1.2) (ite_eq_left rfl)).symm
      change star (ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩))) *
          ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩)) = _
      rw [← map_star ιn, ← map_star (unitizationMatAction n),
          ← map_mul ιn, ← map_mul (unitizationMatAction n), hm, ite_eq_left rfl]
      change ιn (unitizationMatAction n (cornerMat n hn_pos 1)) =
        ιn (unitizationMatAction n (cornerMat n hn_pos (unitizationScalarHom B 1)))
      rw [map_one (unitizationScalarHom B)]
    · refine Eq.trans ?_ (congrArg (fun x : DK => x.1.2) (ite_eq_right hij)).symm
      change star (ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩))) *
          ιn (unitizationMatAction n (munitMat n j ⟨0, hn_pos⟩)) = _
      rw [← map_star ιn, ← map_star (unitizationMatAction n),
          ← map_mul ιn, ← map_mul (unitizationMatAction n), hm, ite_eq_right hij,
          map_zero (unitizationMatAction n), map_zero ιn]
      exact (congrArg Prod.snd DoubleAlg.coe_zero).symm

private lemma diffK0_classOf_eq_kappa {DK : Type*} [CStarAlgebra DK]
    (n : ℕ) (g : Unitization ℂ B →⋆ₙₐ[ℂ] DK) (u_vec : Fin n → DK)
    (hu_orth : ∀ i j : Fin n, star (u_vec i) * u_vec j = if i = j then g 1 else 0)
    (r : Mat n (Unitization ℂ B)) (hr : IsStarProjection r)
    (κr : DK) (hκr : IsStarProjection κr)
    (hsum_u : ∑ i : Fin n, ∑ j : Fin n, u_vec i * g (r i j) * star (u_vec j) = κr) :
    K0Unital.classOf (mapMatNU n g r)
      ⟨show mapMatNU n g r * mapMatNU n g r = mapMatNU n g r by rw [← map_mul, hr.isIdempotentElem.eq],
       show star (mapMatNU n g r) = mapMatNU n g r by rw [← map_star, hr.isSelfAdjoint.star_eq]⟩ =
    K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => κr) (isStarProjection_mat1 hκr) := by
  let u0 : DK := g 1
  have hg_mul_u0 : ∀ z, g z * u0 = g z := fun z => by change g z * g 1 = g z; rw [← map_mul, mul_one]
  let W : Matrix (Fin 1) (Fin n) DK := Matrix.of fun _ j => u_vec j
  let M : Mat n DK := mapMatNU n g r
  let V : Matrix (Fin 1) (Fin n) DK := W * M
  have hVV : V * Vᴴ = Matrix.of fun (_ _ : Fin 1) => κr := by
    refine Matrix.ext fun i j => ?_
    have h1 : V * Vᴴ = W * (M * Mᴴ) * Wᴴ := by
      change (W * M) * (W * M)ᴴ = W * (M * Mᴴ) * Wᴴ
      rw [Matrix.conjTranspose_mul]
      calc (W * M) * (Mᴴ * Wᴴ) = W * (M * (Mᴴ * Wᴴ)) := Matrix.mul_assoc _ _ _
        _ = W * ((M * Mᴴ) * Wᴴ) := by rw [← Matrix.mul_assoc M]
        _ = W * (M * Mᴴ) * Wᴴ := (Matrix.mul_assoc _ _ _).symm
    rw [h1, show Mᴴ = star M from rfl,
      ← map_star, hr.isSelfAdjoint.star_eq, ← map_mul, hr.isIdempotentElem.eq]
    change (W * M * Wᴴ) i j = κr
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, M, Matrix.of_apply, Finset.sum_mul,
      mul_assoc, mapMatNU_apply]
    exact (Finset.sum_comm).trans (by simpa only [mul_assoc] using hsum_u)
  have hVtV : Vᴴ * V = M := by
    have h1 : Vᴴ * V = Mᴴ * (Wᴴ * W) * M := by
      change (W * M)ᴴ * (W * M) = Mᴴ * (Wᴴ * W) * M
      rw [Matrix.conjTranspose_mul]
      calc (Mᴴ * Wᴴ) * (W * M) = Mᴴ * (Wᴴ * (W * M)) := Matrix.mul_assoc _ _ _
        _ = Mᴴ * ((Wᴴ * W) * M) := by rw [← Matrix.mul_assoc Wᴴ]
        _ = Mᴴ * (Wᴴ * W) * M := (Matrix.mul_assoc _ _ _).symm
    have hWW : Wᴴ * W = Matrix.of fun i j : Fin n => if i = j then u0 else 0 := Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one, W, Matrix.of_apply]
      exact hu_orth i j
    rw [h1, hWW, show Mᴴ = star M from rfl, ← map_star, hr.isSelfAdjoint.star_eq]
    have hmid_mat : M * (Matrix.of fun i j : Fin n => if i = j then u0 else 0) = M :=
      Matrix.ext fun i j => by
        simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, M, mapMatNU_apply, hg_mul_u0]
    rw [hmid_mat, ← map_mul, hr.isIdempotentElem.eq]
  have hMr : IsStarProjection M :=
    ⟨show M * M = M by rw [← map_mul, hr.isIdempotentElem.eq],
     show star M = M by rw [← map_star, hr.isSelfAdjoint.star_eq]⟩
  exact congrArg K0Unital.of (Quotient.sound
    (show ProjZeroEq ⟨n, M, hMr⟩ ⟨1, Matrix.of fun (_ _ : Fin 1) => κr, isStarProjection_mat1 hκr⟩
      from ⟨V, hVtV, hVV⟩))

private lemma stdHilbertTailProj_idem (n : ℕ) :
    (stdHilbertTailProj (B := B) n).comp (stdHilbertTailProj (B := B) n) =
      stdHilbertTailProj (B := B) n := by
  let Ψ := stdFiniteAddHilbertEquiv (B := B) n
  exact Adjointable.ext fun x => by
    change Ψ (diagOp 0 (Adjointable.id B (StdHilbert B)) (Ψ.symm (Ψ (diagOp 0 (Adjointable.id B (StdHilbert B)) (Ψ.symm x))))) =
      Ψ (diagOp 0 (Adjointable.id B (StdHilbert B)) (Ψ.symm x))
    rw [Ψ.left_inv]
    exact congrArg Ψ.toAdjointable (directSum_ext
      (by rw [diagOp_fst_val, diagOp_fst_val]; simp)
      (by rw [diagOp_snd_val, diagOp_snd_val]; rfl))

private lemma stdHilbertTailProj_adj (n : ℕ) :
    (stdHilbertTailProj (B := B) n).adj = stdHilbertTailProj (B := B) n := by
  let Ψ := stdFiniteAddHilbertEquiv (B := B) n
  change (Ψ.toAdjointable.comp ((diagOp 0 (Adjointable.id B (StdHilbert B))).comp Ψ.symm.toAdjointable)).adj = _
  rw [Adjointable.adj_comp, Adjointable.adj_comp, diagOp_adj, Adjointable.adj_id]; rfl

private lemma stdFinIncl_mul_tailProj (n : ℕ)
    (T : Adjointable B (StdFinite n B) (StdFinite n B)) :
    stdFinIncl (B := B) n T * stdHilbertTailProj (B := B) n = 0 := by
  let Ψ := stdFiniteAddHilbertEquiv (B := B) n
  exact Adjointable.ext fun x => by
    change Ψ (diagOp T 0 (Ψ.symm (Ψ (diagOp 0 (Adjointable.id B (StdHilbert B)) (Ψ.symm x))))) = 0
    rw [Ψ.left_inv]
    exact (congrArg Ψ.toAdjointable (directSum_ext (B := B) (E₁ := StdFinite n B) (E₂ := StdHilbert B)
      (by rw [diagOp_fst_val T 0 _, diagOp_fst_val 0 _ _]; exact T.map_zero)
      (by rw [diagOp_snd_val T 0 _]; rfl))).trans Ψ.toAdjointable.map_zero

private lemma tailProj_mul_stdFinIncl (n : ℕ)
    (T : Adjointable B (StdFinite n B) (StdFinite n B)) :
    stdHilbertTailProj (B := B) n * stdFinIncl (B := B) n T = 0 := by
  let Ψ := stdFiniteAddHilbertEquiv (B := B) n
  exact Adjointable.ext fun x => by
    change Ψ (diagOp 0 (Adjointable.id B (StdHilbert B)) (Ψ.symm (Ψ (diagOp T 0 (Ψ.symm x))))) = 0
    rw [Ψ.left_inv]
    exact (congrArg Ψ.toAdjointable (directSum_ext (B := B) (E₁ := StdFinite n B) (E₂ := StdHilbert B)
      (by rw [diagOp_fst_val 0 _ _]; rfl)
      (by rw [diagOp_snd_val 0 _ _, diagOp_snd_val T 0 _]; rfl))).trans Ψ.toAdjointable.map_zero

private lemma diffK0CornerHom_inr_eq (n : ℕ) (hn_pos : 0 < n) (b : B) :
    diffK0CornerHom (B := B) n hn_pos (Unitization.inr b) =
      DoubleAlg.inlHom (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
        (stdCornerCompact B b) := by
  let ιn := stdFinIncl (B := B) n
  let sB := unitizationScalarHom B
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · change ιn (unitizationMatAction n (cornerMat n hn_pos (Unitization.inr b))) =
      (stdCornerCompact B b).1
    exact Adjointable.ext fun v => StdHilbert.ext fun k => by
      by_cases hk : k = 0
      · subst hk
        rw [stdCornerCompact_apply_seq_zero]
        simp only [ιn, stdFinIncl, stdFiniteAddHilbertEquiv, unitizationMatAction,
          hn_pos, ↓reduceIte, Fin.zero_eta, NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk,
          Adjointable.comp_apply, diagOp_fst_val]
        change (∑ j : Fin n,
          ((cornerMat n hn_pos (Unitization.inr b) ⟨0, hn_pos⟩ j).fst • v.seq j.val +
           (cornerMat n hn_pos (Unitization.inr b) ⟨0, hn_pos⟩ j).snd * v.seq j.val)) = b * v.seq 0
        rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
        · change (Unitization.inr b).fst • v.seq 0 + (Unitization.inr b).snd * v.seq 0 = b * v.seq 0
          simp
        · intro x _ hx; simp [cornerMat, hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hrhs : ((stdCornerCompact B b).1 v).seq k = 0 := by
          rw [← isoCorner_stdSingle0]
          change ((StdHilbert.stdSingle B 0) (leftMulOp B b ((StdHilbert.stdSingle B 0).adj v))).seq k = 0
          simp [StdHilbert.stdSingle, hk]
        rw [hrhs]
        by_cases hlt : k < n
        · simp only [ιn, stdFinIncl, stdFiniteAddHilbertEquiv, unitizationMatAction,
            hlt, ↓reduceIte, NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk,
            Adjointable.comp_apply, diagOp_fst_val]
          change (∑ j : Fin n,
            ((cornerMat n hn_pos (Unitization.inr b) ⟨k, hlt⟩ j).fst • v.seq j.val +
             (cornerMat n hn_pos (Unitization.inr b) ⟨k, hlt⟩ j).snd * v.seq j.val)) = 0
          simp [cornerMat, show (⟨k, hlt⟩ : Fin n) ≠ ⟨0, hn_pos⟩ from fun h => hk (congrArg Fin.val h)]
        · simp [ιn, stdFinIncl, stdFiniteAddHilbertEquiv, unitizationMatAction, hk, hlt]
  · change ιn (unitizationMatAction n (cornerMat n hn_pos (sB (Unitization.inr b)))) = 0
    have hz : cornerMat n hn_pos (sB (Unitization.inr b)) = 0 := Matrix.ext fun a b_1 => by
      simp [cornerMat, sB, unitizationScalarHom_apply]
    rw [hz, map_zero, map_zero]

private lemma starLift_inr_apply {A C : Type*}
    [NonUnitalCStarAlgebra A] [CStarAlgebra C] (φ : A →⋆ₙₐ[ℂ] C) (a : A) :
    Unitization.starLift φ (Unitization.inr a) = φ a := by
  exact congrArg (fun f : A →⋆ₙₐ[ℂ] C => f a) (Unitization.starLift.symm_apply_apply φ)

private lemma diffK0_g'_eq (n : ℕ) (hn_pos : 0 < n) (z : Unitization ℂ B) :
    let hK := idealEmbedding_compactIncl (B := B) (E := StdHilbert B)
    let g := diffK0CornerHom (B := B) n hn_pos
    let g' := Unitization.starLift ((DoubleAlg.inlHom hK).comp (stdCornerCompact B))
    g' z = g z + z.fst • (1 - g 1) := by
  intro hK g g'
  cases z using Unitization.ind with
  | inl_add_inr c b =>
    let φ : B →⋆ₙₐ[ℂ] DoubleAlg hK := (DoubleAlg.inlHom hK).comp (stdCornerCompact B)
    have hinr : g' (Unitization.inr b) = φ b := starLift_inr_apply φ b
    have hgb : g (Unitization.inr b) = φ b := diffK0CornerHom_inr_eq n hn_pos b
    rw [map_add, hinr, map_add, hgb, ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]
    have hfst : ((c • (1 : Unitization ℂ B) + Unitization.inr b) : Unitization ℂ B).fst = c := by
      simp
    change c • (1 : DoubleAlg hK) + φ b =
      c • g 1 + φ b + ((c • (1 : Unitization ℂ B) + Unitization.inr b) : Unitization ℂ B).fst •
        (1 - g 1)
    rw [hfst, smul_sub]; abel

private lemma diffK0_hsplit_PQ_aux
    (E_D APQ AQQ P₀Q₀ Q₀Q₀ : DoubleAlg (idealEmbedding_compactIncl (B := B) (E := StdHilbert B)))
    (hED_proj : IsStarProjection E_D) (hAPQ_proj : IsStarProjection APQ)
    (hAQQ_proj : IsStarProjection AQQ)
    (h1_orth_l : APQ * E_D = 0) (h1_orth_r : E_D * APQ = 0)
    (h2_orth_l : AQQ * E_D = 0) (h2_orth_r : E_D * AQQ = 0)
    (hP_eq : P₀Q₀ = APQ + E_D) (hQ_eq : Q₀Q₀ = AQQ + E_D)
    (hP₀Q₀_proj : IsStarProjection P₀Q₀) (hQ₀Q₀_proj : IsStarProjection Q₀Q₀) :
    K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => P₀Q₀) (isStarProjection_mat1 hP₀Q₀_proj) -
      K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => Q₀Q₀) (isStarProjection_mat1 hQ₀Q₀_proj) =
      K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => APQ) (isStarProjection_mat1 hAPQ_proj) -
      K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => AQQ) (isStarProjection_mat1 hAQQ_proj) := by
  have h1 := diffK0_add_orth hED_proj hAPQ_proj h1_orth_l h1_orth_r
  have h2 := diffK0_add_orth hED_proj hAQQ_proj h2_orth_l h2_orth_r
  let DK := DoubleAlg (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
  have hcl : ∀ (M₁ M₂ : Mat 1 DK) (h₁ : IsStarProjection M₁) (h₂ : IsStarProjection M₂),
      M₁ = M₂ → K0Unital.classOf M₁ h₁ = K0Unital.classOf M₂ h₂ := by
    rintro M _ h₁ h₂ rfl; rfl
  have hc1 := (hcl _ _ (isStarProjection_mat1 hP₀Q₀_proj) _
    (Matrix.ext fun _ _ => hP_eq : (Matrix.of fun _ _ => P₀Q₀) = Matrix.of fun _ _ => APQ + E_D)).trans h1
  have hc2 := (hcl _ _ (isStarProjection_mat1 hQ₀Q₀_proj) _
    (Matrix.ext fun _ _ => hQ_eq : (Matrix.of fun _ _ => Q₀Q₀) = Matrix.of fun _ _ => AQQ + E_D)).trans h2
  rw [hc1, hc2]; abel

private lemma diffK0_hsum_u (n : ℕ) (hn_pos : 0 < n) (r : Mat n (Unitization ℂ B)) :
    let hK := idealEmbedding_compactIncl (B := B) (E := StdHilbert B)
    let DK := DoubleAlg hK
    let ιn := stdFinIncl (B := B) n
    let sB := unitizationScalarHom B
    let g : Unitization ℂ B →⋆ₙₐ[ℂ] DK := diffK0CornerHom n hn_pos
    let u_vec (i : Fin n) : DK :=
      ⟨(ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩)),
        ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩))), ⟨0, by simp⟩⟩
    ∑ i : Fin n, ∑ j : Fin n, u_vec i * g (r i j) * star (u_vec j) =
      ⟨(ιn (unitizationMatAction n r), ιn (unitizationMatAction n (mapMat n sB r))),
       ⟨⟨ιn (cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix (fun i j => (r i j).snd))),
         stdFinIncl_mem_compact n _⟩,
        stdFinIncl_sub_snd n r⟩⟩ := by
  intro hK DK ιn sB g u_vec
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · rw [DoubleAlg.coe_sum, Prod.fst_sum]
    calc ∑ i : Fin n, ((∑ j : Fin n, u_vec i * g (r i j) * star (u_vec j) : DK).1).1
        = ∑ i : Fin n, ∑ j : Fin n,
            ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩)) *
            ιn (unitizationMatAction n (cornerMat n hn_pos (r i j))) *
            star (ιn (unitizationMatAction n (munitMat n j ⟨0, hn_pos⟩))) :=
          Finset.sum_congr rfl fun i _ => by rw [DoubleAlg.coe_sum, Prod.fst_sum]; rfl
      _ = ιn (unitizationMatAction n r) := by
          simp only [← map_star ιn, ← map_star (unitizationMatAction n),
            ← map_mul ιn, ← map_mul (unitizationMatAction n),
            ← map_sum ιn, ← map_sum (unitizationMatAction n)]
          exact congrArg (fun M => ιn (unitizationMatAction n M)) (sum_munitMat_corner_munitMat n hn_pos r)
  · rw [DoubleAlg.coe_sum, Prod.snd_sum]
    calc ∑ i : Fin n, ((∑ j : Fin n, u_vec i * g (r i j) * star (u_vec j) : DK).1).2
        = ∑ i : Fin n, ∑ j : Fin n,
            ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩)) *
            ιn (unitizationMatAction n (cornerMat n hn_pos (sB (r i j)))) *
            star (ιn (unitizationMatAction n (munitMat n j ⟨0, hn_pos⟩))) :=
          Finset.sum_congr rfl fun i _ => by rw [DoubleAlg.coe_sum, Prod.snd_sum]; rfl
      _ = ιn (unitizationMatAction n (mapMat n sB r)) := by
          simp only [← map_star ιn, ← map_star (unitizationMatAction n),
            ← map_mul ιn, ← map_mul (unitizationMatAction n),
            ← map_sum ιn, ← map_sum (unitizationMatAction n)]
          exact congrArg (fun M => ιn (unitizationMatAction n M))
            (sum_munitMat_corner_munitMat n hn_pos (mapMat n sB r))

private lemma diffK0_hsplit_g' (n : ℕ) (p : Mat n (Unitization ℂ B)) (hp : IsStarProjection p) :
    let hK := idealEmbedding_compactIncl (B := B) (E := StdHilbert B)
    let DK := DoubleAlg hK
    let g' : Unitization ℂ B →⋆ₐ[ℂ] DK :=
      Unitization.starLift ((DoubleAlg.inlHom hK).comp (stdCornerCompact B))
    let q := mapMat n (unitizationScalarHom B) p
    K0.equivK0Unital DK
      (K0.map (DoubleAlg.inlHom hK) (K0.map (stdCornerCompact B) (K0.classOfSubScalar p hp))) =
      K0Unital.classOf (mapMat n g' p) (IsStarProjection.map hp (mapMat n g')) -
      K0Unital.classOf (mapMat n g' q)
        (IsStarProjection.map (IsStarProjection.map hp (mapMat n (unitizationScalarHom B))) (mapMat n g')) := by
  intro hK DK g' q
  let φ : B →⋆ₙₐ[ℂ] DK := (DoubleAlg.inlHom hK).comp (stdCornerCompact B)
  have hcomp : ((StarAlgHom.snd ℂ ℂ DK).comp (K0.unitizationSplitEquiv DK).toStarAlgHom).comp
      (Unitization.starMap φ) = g' := by
    apply StarAlgHom.ext; intro z
    cases z using Unitization.ind with
    | inl_add_inr c b =>
      have h1 : g' (Unitization.inr b) = φ b := starLift_inr_apply φ b
      have h2 : Unitization.starLift (NonUnitalStarAlgHom.id ℂ DK) (Unitization.inr (φ b)) = φ b :=
        starLift_inr_apply (NonUnitalStarAlgHom.id ℂ DK) (φ b)
      change Unitization.starLift (NonUnitalStarAlgHom.id ℂ DK)
          (Unitization.starMap φ (Unitization.inl c + Unitization.inr b)) =
        g' (Unitization.inl c + Unitization.inr b)
      rw [map_add, ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes, Unitization.starMap_inr,
        map_add, map_add, h1, h2, AlgHomClass.commutes, AlgHomClass.commutes]
  rw [← AddMonoidHom.comp_apply, ← K0.map_comp]
  change K0Unital.map (StarAlgHom.snd ℂ ℂ DK)
    (K0Unital.map (K0.unitizationSplitEquiv DK).toStarAlgHom
      (K0Unital.map (Unitization.starMap φ) (K0.classOfSubScalar p hp).1)) = _
  rw [← AddMonoidHom.comp_apply, ← K0Unital.map_comp,
      ← AddMonoidHom.comp_apply, ← K0Unital.map_comp, hcomp,
      show (K0.classOfSubScalar p hp).1 = K0Unital.classOf p hp -
        K0Unital.classOf q (IsStarProjection.map hp (mapMat n (unitizationScalarHom B))) from rfl,
      map_sub, K0Unital.map_classOf, K0Unital.map_classOf]

private lemma diffK0_hsnd0 {I A : Type v} [NonUnitalCStarAlgebra I] [CStarAlgebra A]
    {φ : I →⋆ₙₐ[ℂ] A} (hφ : IdealEmbedding φ)
    (x y : DoubleAlg hφ) (hx : IsStarProjection x) (hy : IsStarProjection y)
    (heq : x.1.2 = y.1.2) :
    K0.map (DoubleAlg.sndHom hφ) ((K0.equivK0Unital (DoubleAlg hφ)).symm
      (K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => x) (isStarProjection_mat1 hx) -
       K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => y) (isStarProjection_mat1 hy))) = 0 := by
  apply (K0.equivK0Unital A).injective
  let sD : DoubleAlg hφ →⋆ₐ[ℂ] A :=
    { (DoubleAlg.sndHom hφ).toNonUnitalAlgHom with
      map_one' := rfl, commutes' := fun _ => rfl, map_star' := fun _ => rfl }
  let z : K0Unital (DoubleAlg hφ) :=
    K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => x) (isStarProjection_mat1 hx) -
    K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => y) (isStarProjection_mat1 hy)
  have hnat := K0.equivK0Unital_naturality sD ((K0.equivK0Unital (DoubleAlg hφ)).symm z)
  rw [AddEquiv.apply_symm_apply, (K0Unital.map sD).map_sub, K0Unital.map_classOf, K0Unital.map_classOf] at hnat
  have hmat : mapMat 1 sD (Matrix.of fun (_ _ : Fin 1) => x) =
      mapMat 1 sD (Matrix.of fun (_ _ : Fin 1) => y) :=
    Matrix.ext fun _ _ => heq
  rw [map_zero]; refine hnat.trans (sub_eq_zero.mpr ?_)
  have hcl : ∀ (M₁ M₂ : Mat 1 A) (h₁ : IsStarProjection M₁) (h₂ : IsStarProjection M₂),
      M₁ = M₂ → K0Unital.classOf M₁ h₁ = K0Unital.classOf M₂ h₂ := by
    rintro M _ _ _ rfl; rfl
  exact hcl _ _ _ _ hmat

private lemma diffK0_decomp_eq (n : ℕ)
    (T : Adjointable B (StdFinite n B) (StdFinite n B))
    (T₀ : Adjointable B (StdHilbert B) (StdHilbert B))
    (hdef : T₀ = (stdFiniteAddHilbertEquiv (B := B) n).toAdjointable.comp
      ((diagOp T (Adjointable.id B (StdHilbert B))).comp
        (stdFiniteAddHilbertEquiv (B := B) n).symm.toAdjointable)) :
    T₀ = stdFinIncl (B := B) n T + stdHilbertTailProj (B := B) n := by
  let Ψ := stdFiniteAddHilbertEquiv (B := B) n
  rw [hdef]; exact Adjointable.ext fun x => by
    change Ψ (diagOp T 1 (Ψ.symm x)) = Ψ (diagOp T 0 (Ψ.symm x)) + Ψ (diagOp 0 1 (Ψ.symm x))
    rw [← Ψ.toAdjointable.map_add]
    exact congrArg Ψ.toAdjointable (directSum_ext (B := B) (E₁ := StdFinite n B) (E₂ := StdHilbert B)
      (by change ((diagOp T 1).toFun (Ψ.symm x)).1 =
            ((diagOp T 0).toFun (Ψ.symm x)).1 + ((diagOp 0 1).toFun (Ψ.symm x)).1
          rw [diagOp_fst_val, diagOp_fst_val, diagOp_fst_val]; simp)
      (by change ((diagOp T 1).toFun (Ψ.symm x)).2 =
            ((diagOp T 0).toFun (Ψ.symm x)).2 + ((diagOp 0 1).toFun (Ψ.symm x)).2
          rw [diagOp_snd_val, diagOp_snd_val, diagOp_snd_val]; simp))

private lemma doubleAlg_isStarProjection {I A : Type v} [NonUnitalCStarAlgebra I] [CStarAlgebra A]
    {φ : I →⋆ₙₐ[ℂ] A} (hφ : IdealEmbedding φ) {x y : A}
    (hmem : x - y ∈ Set.range φ) (hx : IsStarProjection x) (hy : IsStarProjection y) :
    @IsStarProjection (DoubleAlg hφ) _ _ ⟨(x, y), hmem⟩ :=
  ⟨DoubleAlg.ext hx.isIdempotentElem.eq hy.isIdempotentElem.eq,
   DoubleAlg.ext hx.isSelfAdjoint.star_eq hy.isSelfAdjoint.star_eq⟩

private lemma diffK0_hmv_g (n : ℕ) (hn_pos : 0 < n) (r : Mat n (Unitization ℂ B)) (hr : IsStarProjection r) :
    let hK := idealEmbedding_compactIncl (B := B) (E := StdHilbert B)
    let DK := DoubleAlg hK
    let ιn := stdFinIncl (B := B) n
    let sB := unitizationScalarHom B
    let g : Unitization ℂ B →⋆ₙₐ[ℂ] DK := diffK0CornerHom n hn_pos
    let κr : DK :=
      ⟨(ιn (unitizationMatAction n r), ιn (unitizationMatAction n (mapMat n sB r))),
       ⟨⟨ιn (cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix (fun i j => (r i j).snd))),
         stdFinIncl_mem_compact n _⟩,
        stdFinIncl_sub_snd n r⟩⟩
    have hκr : IsStarProjection κr :=
      doubleAlg_isStarProjection hK _
        (IsStarProjection.map (IsStarProjection.map hr (unitizationMatAction n)) ιn)
        (IsStarProjection.map (IsStarProjection.map (IsStarProjection.map hr (mapMat n sB)) (unitizationMatAction n)) ιn)
    K0Unital.classOf (mapMatNU n g r)
      ⟨show mapMatNU n g r * mapMatNU n g r = mapMatNU n g r by rw [← map_mul, hr.isIdempotentElem.eq],
       show star (mapMatNU n g r) = mapMatNU n g r by rw [← map_star, hr.isSelfAdjoint.star_eq]⟩ =
      K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => κr) (isStarProjection_mat1 hκr) := by
  intro hK DK ιn sB g κr hκr
  let u_vec (i : Fin n) : DK :=
    ⟨(ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩)),
      ιn (unitizationMatAction n (munitMat n i ⟨0, hn_pos⟩))), ⟨0, by simp⟩⟩
  exact diffK0_classOf_eq_kappa n g u_vec (diffK0_u_orth n hn_pos) r hr κr hκr
    (diffK0_hsum_u (B := B) n hn_pos r)

private lemma diffK0_hsplit_cancel {DK : Type v} [CStarAlgebra DK]
    (n : ℕ)
    (g : Unitization ℂ B →⋆ₙₐ[ℂ] DK)
    (g' : Unitization ℂ B →⋆ₐ[ℂ] DK)
    (hu0_proj : IsStarProjection (g 1))
    (hu0_mul_g : ∀ z, g 1 * g z = g z)
    (hg_mul_u0 : ∀ z, g z * g 1 = g z)
    (hg'_eq : ∀ z : Unitization ℂ B, g' z = g z + z.fst • (1 - g 1))
    (p : Mat n (Unitization ℂ B)) (hp : IsStarProjection p) :
    let q := mapMat n (unitizationScalarHom B) p
    let hq : IsStarProjection q := IsStarProjection.map hp (mapMat n (unitizationScalarHom B))
    K0Unital.classOf (mapMatNU n g p)
      ⟨show mapMatNU n g p * mapMatNU n g p = mapMatNU n g p by rw [← map_mul, hp.isIdempotentElem.eq],
       show star (mapMatNU n g p) = mapMatNU n g p by rw [← map_star, hp.isSelfAdjoint.star_eq]⟩ -
    K0Unital.classOf (mapMatNU n g q)
      ⟨show mapMatNU n g q * mapMatNU n g q = mapMatNU n g q by rw [← map_mul, hq.isIdempotentElem.eq],
       show star (mapMatNU n g q) = mapMatNU n g q by rw [← map_star, hq.isSelfAdjoint.star_eq]⟩ =
    K0Unital.classOf (mapMat n g' p) (IsStarProjection.map hp (mapMat n g')) -
    K0Unital.classOf (mapMat n g' q) (IsStarProjection.map hq (mapMat n g')) := by
  intro q hq
  have hqq : mapMat n (unitizationScalarHom B) q = q := Matrix.ext fun i j => by
    simp [q, mapMat_apply, unitizationScalarHom_apply]
  letI : PartialOrder DK := CStarAlgebra.spectralOrder DK
  letI : StarOrderedRing DK := CStarAlgebra.spectralOrderedRing DK
  rw [k0_classOf_split_unitization_hom n g g' hu0_proj hu0_mul_g hg_mul_u0 hg'_eq p hp,
      k0_classOf_split_unitization_hom n g g' hu0_proj hu0_mul_g hg_mul_u0 hg'_eq q hq]
  have heq : ∀ (M₁ M₂ : Mat n DK) (h₁ : IsStarProjection M₁) (h₂ : IsStarProjection M₂),
      M₁ = M₂ → K0Unital.classOf M₁ h₁ = K0Unital.classOf M₂ h₂ := by
    rintro M _ _ _ rfl; rfl
  exact (show ∀ a b c : K0Unital DK, a - b = (a + c) - (b + c) from fun _ _ _ => by abel) _ _ _ |>.trans
    (congrArg₂ Sub.sub rfl (congrArg₂ Add.add rfl (heq _ _ _ _ (congrArg _ hqq.symm))))

private lemma diffK0_P0_Q0_eq {n : ℕ} (hn_pos : 0 < n)
    (p : Mat n (Unitization ℂ B)) (hp : IsStarProjection p)
    (P₀ Q₀ : Adjointable B (StdHilbert B) (StdHilbert B))
    (hP0_def : P₀ = (stdFiniteAddHilbertEquiv (B := B) n).toAdjointable.comp
      ((diagOp (unitizationMatAction n p) (Adjointable.id B (StdHilbert B))).comp
        (stdFiniteAddHilbertEquiv (B := B) n).symm.toAdjointable))
    (hQ0_def : Q₀ = (stdFiniteAddHilbertEquiv (B := B) n).toAdjointable.comp
      ((diagOp (unitizationMatAction n (mapMat n (unitizationScalarHom B) p)) (Adjointable.id B (StdHilbert B))).comp
        (stdFiniteAddHilbertEquiv (B := B) n).symm.toAdjointable))
    (hP0_proj : IsStarProjection P₀) (hQ0_proj : IsStarProjection Q₀)
    (hPQ_K : P₀ - Q₀ ∈ compactClosedStarIdeal B (StdHilbert B)) :
    DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
      (fun (_ _ : Fin 1) => P₀ : Mat 1 (Adjointable B (StdHilbert B) (StdHilbert B)))
      (fun (_ _ : Fin 1) => Q₀ : Mat 1 (Adjointable B (StdHilbert B) (StdHilbert B)))
      (isStarProjection_mat1 hP0_proj)
      (isStarProjection_mat1 hQ0_proj)
      (fun _ _ => ⟨⟨P₀ - Q₀, hPQ_K⟩, rfl⟩) =
      (K0.compactEquiv B).symm (K0.classOfSubScalar p hp) := by
  let sB := unitizationScalarHom B
  let q := mapMat n sB p
  have hq : IsStarProjection q := IsStarProjection.map hp (mapMat n sB)
  let P := unitizationMatAction n p
  let Q := unitizationMatAction n q
  have hP : IsStarProjection P := IsStarProjection.map hp (unitizationMatAction n)
  have hQ : IsStarProjection Q := IsStarProjection.map hq (unitizationMatAction n)
  rw [show (K0.compactEquiv B).symm (K0.classOfSubScalar p hp) =
    K0.map (stdCornerCompact B) (K0.classOfSubScalar p hp) from
    congrFun (congrArg DFunLike.coe (K0.compactEquiv_symm_eq_map B)) _]
  let hK := idealEmbedding_compactIncl (B := B) (E := StdHilbert B)
  let DK := DoubleAlg hK
  let ιn := stdFinIncl (B := B) n
  let e_n := stdHilbertTailProj (B := B) n
  have hP0_decomp : P₀ = ιn P + e_n := diffK0_decomp_eq n P P₀ hP0_def
  have hQ0_decomp : Q₀ = ιn Q + e_n := diffK0_decomp_eq n Q Q₀ hQ0_def
  let E_D : DK := ⟨(e_n, e_n), ⟨0, by simp⟩⟩
  have he_n_proj : IsStarProjection e_n := ⟨stdHilbertTailProj_idem n, stdHilbertTailProj_adj n⟩
  have hED_proj : IsStarProjection E_D := doubleAlg_isStarProjection hK _ he_n_proj he_n_proj
  let g : Unitization ℂ B →⋆ₙₐ[ℂ] DK := diffK0CornerHom n hn_pos
  let u0 : DK := g 1
  have hu0_proj : IsStarProjection u0 :=
    ⟨show g 1 * g 1 = g 1 by rw [← map_mul, one_mul],
     show star (g 1) = g 1 by rw [← map_star, star_one]⟩
  have hu0_mul_g : ∀ z, u0 * g z = g z := fun z => by change g 1 * g z = g z; rw [← map_mul, one_mul]
  have hg_mul_u0 : ∀ z, g z * u0 = g z := fun z => by change g z * g 1 = g z; rw [← map_mul, mul_one]
  let g' : Unitization ℂ B →⋆ₐ[ℂ] DK :=
    Unitization.starLift ((DoubleAlg.inlHom hK).comp (stdCornerCompact B))
  have hg'_eq : ∀ z : Unitization ℂ B, g' z = g z + z.fst • (1 - u0) :=
    diffK0_g'_eq n hn_pos
  apply (K0.map_injective_of_splitExact (DoubleAlg.inlHom_injective hK) (DoubleAlg.exact_inl_snd hK) (DoubleAlg.snd_comp_diag hK))
  dsimp only [DoubleAlg.diffK0]
  rw [DoubleAlg.map_inl_splitProj]
  let P_D : DK := ⟨(P₀, Q₀), ⟨⟨P₀ - Q₀, hPQ_K⟩, rfl⟩⟩
  let Q_D : DK := ⟨(Q₀, Q₀), ⟨0, by simp⟩⟩
  have hP_D : IsStarProjection P_D := doubleAlg_isStarProjection hK _ hP0_proj hQ0_proj
  have hQ_D : IsStarProjection Q_D := doubleAlg_isStarProjection hK _ hQ0_proj hQ0_proj
  have hsnd0 := diffK0_hsnd0 hK P_D Q_D hP_D hQ_D rfl
  have hzero : K0.map (DoubleAlg.diagHom hK)
      (K0.map (DoubleAlg.sndHom hK)
        ((K0.equivK0Unital DK).symm
          (K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => P_D) (isStarProjection_mat1 hP_D) -
           K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => Q_D) (isStarProjection_mat1 hQ_D)))) = 0 := by
    rw [hsnd0, map_zero]
  refine (sub_eq_self.mpr hzero).trans ?_
  apply (K0.equivK0Unital DK).injective
  rw [AddEquiv.apply_symm_apply, diffK0_hsplit_g' (B := B) n p hp]
  let APQ : DK :=
    ⟨(ιn P, ιn Q),
     ⟨⟨ιn (cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix (fun i j => (p i j).snd))),
       stdFinIncl_mem_compact n _⟩,
      stdFinIncl_sub_snd n p⟩⟩
  let AQQ : DK := ⟨(ιn Q, ιn Q), ⟨0, by simp⟩⟩
  have hAPQ_proj : IsStarProjection APQ :=
    doubleAlg_isStarProjection hK _ (IsStarProjection.map hP ιn) (IsStarProjection.map hQ ιn)
  have hAQQ_proj : IsStarProjection AQQ :=
    doubleAlg_isStarProjection hK _ (IsStarProjection.map hQ ιn) (IsStarProjection.map hQ ιn)
  have hsplit_PQ : K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => P_D) (isStarProjection_mat1 hP_D) -
      K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => Q_D) (isStarProjection_mat1 hQ_D) =
      K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => APQ) (isStarProjection_mat1 hAPQ_proj) -
      K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => AQQ) (isStarProjection_mat1 hAQQ_proj) :=
    diffK0_hsplit_PQ_aux E_D APQ AQQ P_D Q_D hED_proj hAPQ_proj hAQQ_proj
      (DoubleAlg.ext (stdFinIncl_mul_tailProj n P) (stdFinIncl_mul_tailProj n Q))
      (DoubleAlg.ext (tailProj_mul_stdFinIncl n P) (tailProj_mul_stdFinIncl n Q))
      (DoubleAlg.ext (stdFinIncl_mul_tailProj n Q) (stdFinIncl_mul_tailProj n Q))
      (DoubleAlg.ext (tailProj_mul_stdFinIncl n Q) (tailProj_mul_stdFinIncl n Q))
      (DoubleAlg.ext hP0_decomp hQ0_decomp)
      (DoubleAlg.ext hQ0_decomp hQ0_decomp) hP_D hQ_D
  have hmv_p := diffK0_hmv_g (B := B) n hn_pos p hp
  have hmv_q := diffK0_hmv_g (B := B) n hn_pos q hq
  have hqq : mapMat n sB q = q := Matrix.ext fun i j => by
    simp [q, sB, mapMat_apply, unitizationScalarHom_apply]
  have hmv_q' : K0Unital.classOf (mapMatNU n g q)
      ⟨show mapMatNU n g q * mapMatNU n g q = mapMatNU n g q by rw [← map_mul, hq.isIdempotentElem.eq],
       show star (mapMatNU n g q) = mapMatNU n g q by rw [← map_star, hq.isSelfAdjoint.star_eq]⟩ =
      K0Unital.classOf (Matrix.of fun (_ _ : Fin 1) => AQQ) (isStarProjection_mat1 hAQQ_proj) := by
    refine hmv_q.trans ?_
    have hcl : ∀ (M₁ M₂ : Mat 1 DK) (h₁ : IsStarProjection M₁) (h₂ : IsStarProjection M₂),
        M₁ = M₂ → K0Unital.classOf M₁ h₁ = K0Unital.classOf M₂ h₂ := by
      rintro M _ _ _ rfl; rfl
    exact hcl _ _ _ _ (Matrix.ext fun _ _ => DoubleAlg.ext rfl (by
      change ιn (unitizationMatAction n (mapMat n sB q)) = ιn (unitizationMatAction n q)
      rw [hqq]))
  refine hsplit_PQ.trans ?_
  rw [← hmv_p, ← hmv_q']
  exact diffK0_hsplit_cancel n g g' hu0_proj hu0_mul_g hg_mul_u0 hg'_eq p hp

private lemma isUnitary_block3_bot {R : Type v} [Ring R] [StarRing R]
    (W : unitary (Mat 2 R)) :
    (![![1, 0, 0], ![0, W.1 0 0, W.1 0 1], ![0, W.1 1 0, W.1 1 1]] : Mat 3 R) ∈ unitary (Mat 3 R) := by
  let A : Mat 3 R := ![![1, 0, 0], ![0, W.1 0 0, W.1 0 1], ![0, W.1 1 0, W.1 1 1]]
  have h1 := fun a b => congrFun (congrFun W.2.1 a) b
  have h2 := fun a b => congrFun (congrFun W.2.2 a) b
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at h1 h2
  have hAstar : star A = ![![1, 0, 0], ![0, star (W.1 0 0), star (W.1 1 0)], ![0, star (W.1 0 1), star (W.1 1 1)]] :=
    Matrix.ext fun i j => by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [A, star_zero, star_one]
  constructor
  · refine Matrix.ext fun i j => ?_
    have hmul : (star A * A) i j = ∑ r : Fin 3, star A i r * A r j := Matrix.mul_apply
    change (star A * A) i j = (1 : Mat 3 R) i j; rw [hmul, hAstar, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A, h1]
  · refine Matrix.ext fun i j => ?_
    have hmul : (A * star A) i j = ∑ r : Fin 3, A i r * star A r j := Matrix.mul_apply
    change (A * star A) i j = (1 : Mat 3 R) i j; rw [hmul, hAstar, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A, h2]

private lemma isUnitary_block3_top {R : Type v} [Ring R] [StarRing R]
    (W : unitary (Mat 2 R)) :
    (![![W.1 0 0, W.1 0 1, 0], ![W.1 1 0, W.1 1 1, 0], ![0, 0, 1]] : Mat 3 R) ∈ unitary (Mat 3 R) := by
  let Bmat : Mat 3 R := ![![W.1 0 0, W.1 0 1, 0], ![W.1 1 0, W.1 1 1, 0], ![0, 0, 1]]
  have h1 := fun a b => congrFun (congrFun W.2.1 a) b
  have h2 := fun a b => congrFun (congrFun W.2.2 a) b
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at h1 h2
  have hBstar : star Bmat = ![![star (W.1 0 0), star (W.1 1 0), 0], ![star (W.1 0 1), star (W.1 1 1), 0], ![0, 0, 1]] :=
    Matrix.ext fun i j => by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [Bmat, star_zero, star_one]
  constructor
  · refine Matrix.ext fun i j => ?_
    have hmul : (star Bmat * Bmat) i j = ∑ r : Fin 3, star Bmat i r * Bmat r j := Matrix.mul_apply
    change (star Bmat * Bmat) i j = (1 : Mat 3 R) i j; rw [hmul, hBstar, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Bmat, h1]
  · refine Matrix.ext fun i j => ?_
    have hmul : (Bmat * star Bmat) i j = ∑ r : Fin 3, Bmat i r * star Bmat r j := Matrix.mul_apply
    change (Bmat * star Bmat) i j = (1 : Mat 3 R) i j; rw [hmul, hBstar, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Bmat, h2]

private lemma isUnitary_swap12 (R : Type v) [Ring R] [StarRing R] :
    (fun i j : Fin 4 => if i = Equiv.swap 1 2 j then (1 : R) else 0 : Mat 4 R) ∈ unitary (Mat 4 R) := by
  let σm : Mat 4 R := fun i j => if i = Equiv.swap 1 2 j then 1 else 0
  have hσstar : star σm = σm := Matrix.ext fun i j => by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    dsimp only [σm]; fin_cases i <;> fin_cases j <;>
      simp [Equiv.swap_apply_def, star_zero, star_one, Fin.ext_iff]
  constructor
  · refine Matrix.ext fun i j => ?_
    have hmul : (star σm * σm) i j = ∑ r : Fin 4, star σm i r * σm r j := Matrix.mul_apply
    change (star σm * σm) i j = (1 : Mat 4 R) i j; rw [hmul, hσstar, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [σm, Equiv.swap_apply_def, Matrix.one_apply]
  · refine Matrix.ext fun i j => ?_
    have hmul : (σm * star σm) i j = ∑ r : Fin 4, σm i r * star σm r j := Matrix.mul_apply
    change (σm * star σm) i j = (1 : Mat 4 R) i j; rw [hmul, hσstar, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [σm, Equiv.swap_apply_def, Matrix.one_apply]

private lemma diffK0_one_sub_swap
    (P₀ Q₀ : Adjointable B (StdHilbert B) (StdHilbert B))
    (hP0_proj : IsStarProjection P₀) (hQ0_proj : IsStarProjection Q₀)
    (hPQ_K : P₀ - Q₀ ∈ compactClosedStarIdeal B (StdHilbert B)) :
    DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
      (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) (Matrix.of fun (_ _ : Fin 1) => 1 - P₀)
      (isStarProjection_mat1 hQ0_proj.one_sub) (isStarProjection_mat1 hP0_proj.one_sub)
      (fun _ _ => ⟨⟨P₀ - Q₀, hPQ_K⟩, by change P₀ - Q₀ = (1 - Q₀) - (1 - P₀); abel⟩) =
      DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
        (Matrix.of fun (_ _ : Fin 1) => P₀) (Matrix.of fun (_ _ : Fin 1) => Q₀)
        (isStarProjection_mat1 hP0_proj) (isStarProjection_mat1 hQ0_proj)
        (fun _ _ => ⟨⟨P₀ - Q₀, hPQ_K⟩, rfl⟩) := by
  let L := Adjointable B (StdHilbert B) (StdHilbert B)
  let Q1 : Mat 1 L := Matrix.of fun _ _ => Q₀
  let P1 : Mat 1 L := Matrix.of fun _ _ => P₀
  have h1Q : (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) = 1 - Q1 :=
    Matrix.ext fun i j => by simp [Q1, Matrix.one_apply, Subsingleton.elim i j]
  have h1P : (Matrix.of fun (_ _ : Fin 1) => 1 - P₀) = 1 - P1 :=
    Matrix.ext fun i j => by simp [P1, Matrix.one_apply, Subsingleton.elim i j]
  have h1sub_mem : ∀ i j : Fin 1, (1 - Q1) i j - (1 - P1) i j ∈ Set.range (compactIncl B (StdHilbert B)) :=
    fun i j => ⟨⟨P₀ - Q₀, hPQ_K⟩, by
      have hsub : (1 - Q1) i j - (1 - P1) i j = (1 - Q₀) - (1 - P₀) := by
        rw [← h1Q, ← h1P]; rfl
      rw [hsub]; change P₀ - Q₀ = (1 - Q₀) - (1 - P₀); abel⟩
  have hQP_mem : ∀ i j : Fin 1, Q1 i j - P1 i j ∈ Set.range (compactIncl B (StdHilbert B)) :=
    fun _ _ => ⟨⟨Q₀ - P₀, by
      rw [show Q₀ - P₀ = -(P₀ - Q₀) by abel]
      exact (compactClosedStarIdeal B (StdHilbert B)).neg_mem hPQ_K⟩, rfl⟩
  have hPQ_mem : ∀ i j : Fin 1, P1 i j - Q1 i j ∈ Set.range (compactIncl B (StdHilbert B)) :=
    fun _ _ => ⟨⟨P₀ - Q₀, hPQ_K⟩, rfl⟩
  have hdiff_congr : ∀ (p₁ p₂ q₁ q₂ : Mat 1 L) (hp₁ : IsStarProjection p₁) (hp₂ : IsStarProjection p₂)
      (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂) (h₁ : _) (h₂ : _),
      p₁ = p₂ → q₁ = q₂ →
      DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B)) p₁ q₁ hp₁ hq₁ h₁ =
      DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B)) p₂ q₂ hp₂ hq₂ h₂ := by
    rintro p _ q _ hp₁ hp₂ hq₁ hq₂ h₁ h₂ rfl rfl; rfl
  have hs1 : DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
      (1 - Q1) (1 - P1) (isStarProjection_mat1 hQ0_proj).one_sub (isStarProjection_mat1 hP0_proj).one_sub
      h1sub_mem =
      DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
        P1 Q1 (isStarProjection_mat1 hP0_proj) (isStarProjection_mat1 hQ0_proj) hPQ_mem := by
    have hstep1 := DoubleAlg.diffK0_one_sub (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
      Q1 P1 (isStarProjection_mat1 hQ0_proj) (isStarProjection_mat1 hP0_proj) hQP_mem
    have hstep2 := DoubleAlg.diffK0_swap (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
      P1 Q1 (isStarProjection_mat1 hP0_proj) (isStarProjection_mat1 hQ0_proj) hPQ_mem
    exact (hdiff_congr _ _ _ _ _ _ _ _ _ _ rfl rfl).trans
      (hstep1.trans ((congrArg Neg.neg hstep2).trans (neg_neg _)))
  exact (hdiff_congr _ _ _ _ _ _ _ _ _ _ h1Q h1P).trans hs1

private lemma k1_symm_classOf_eq_lift (Q : Type*) [CStarAlgebra Q]
    (uQ : unitary Q) :
    let eQ := K0.unitizationSplitEquiv Q
    (K1.equivK1Unital Q).symm (K1Unital.classOf (mat1Unitary uQ)) =
      K1Unital.classOf (⟨Matrix.of fun _ _ => eQ.symm (1, uQ.1), by
        constructor <;> refine Matrix.ext fun i j => ?_
        · rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← map_star, ← map_mul]
          have h1 : star ((1 : ℂ), uQ.1) * (1, uQ.1) = (1 : ℂ × Q) :=
            Prod.ext (by simp) (Unitary.mem_iff.mp uQ.2).1
          rw [h1, map_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
        · rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← map_star, ← map_mul]
          have h1 : ((1 : ℂ), uQ.1) * star ((1 : ℂ), uQ.1) = (1 : ℂ × Q) :=
            Prod.ext (by simp) (Unitary.mem_iff.mp uQ.2).2
          rw [h1, map_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]⟩ : unitary (Mat 1 (Unitization ℂ Q))) := by
  intro eQ
  let uL : unitary (Mat 1 (Unitization ℂ Q)) :=
    ⟨Matrix.of fun _ _ => eQ.symm (1, uQ.1), by
      constructor <;> refine Matrix.ext fun i j => ?_
      · rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← map_star, ← map_mul]
        have h1 : star ((1 : ℂ), uQ.1) * (1, uQ.1) = (1 : ℂ × Q) :=
          Prod.ext (by simp) (Unitary.mem_iff.mp uQ.2).1
        rw [h1, map_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
      · rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← map_star, ← map_mul]
        have h1 : ((1 : ℂ), uQ.1) * star ((1 : ℂ), uQ.1) = (1 : ℂ × Q) :=
          Prod.ext (by simp) (Unitary.mem_iff.mp uQ.2).2
        rw [h1, map_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]⟩
  have heQ_cont : Continuous eQ.toStarAlgHom :=
    AddMonoidHomClass.continuous_of_bound eQ.toStarAlgHom 1 fun x => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le eQ.toStarAlgHom.toNonUnitalStarAlgHom x
  have hsnd_cont : Continuous ⇑(StarAlgHom.snd ℂ ℂ Q) := continuous_snd
  apply (K1.equivK1Unital Q).injective
  rw [AddEquiv.apply_symm_apply]
  change K1Unital.classOf (mat1Unitary uQ) =
    K1Unital.map (StarAlgHom.snd ℂ ℂ Q) hsnd_cont
      (K1Unital.map eQ.toStarAlgHom heQ_cont (K1Unital.classOf uL))
  rw [K1Unital.map_classOf, K1Unital.map_classOf]
  congr 1; exact Subtype.ext (Matrix.ext fun i j => by
    change uQ.1 = (eQ (eQ.symm (1, uQ.1))).2; rw [eQ.apply_symm_apply])

private def liftSplitUnitaryMat (L : Type*) [CStarAlgebra L]
    (eL : Unitization ℂ L ≃⋆ₐ[ℂ] ℂ × L) {m : ℕ} (w : unitary (Mat m L)) :
    unitary (Mat m (Unitization ℂ L)) :=
  let W : Mat m (Unitization ℂ L) := fun a b => eL.symm (if a = b then 1 else 0, w.1 a b)
  ⟨W, by
    have hinj : ∀ a b : Unitization ℂ L, eL a = eL b → a = b := fun _ _ h => eL.injective h
    constructor <;> refine Matrix.ext fun i j => ?_
    · apply hinj
      change eL ((star W * W) i j) = eL ((1 : Mat m (Unitization ℂ L)) i j)
      rw [Matrix.mul_apply, map_sum]
      have hent : ∀ k : Fin m,
          eL (star W i k * W k j) =
          (if i = k then (1 : ℂ) else 0, star (w.1 k i)) *
            (if k = j then (1 : ℂ) else 0, w.1 k j) := fun k => by
        rw [map_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, map_star]
        have h1 : star (eL (eL.symm (if k = i then (1 : ℂ) else 0, w.1 k i))) =
            (if i = k then (1 : ℂ) else 0, star (w.1 k i)) := by
          rw [eL.apply_symm_apply]; refine Prod.ext ?_ rfl
          by_cases h : k = i
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [h1, eL.apply_symm_apply]
      rw [Finset.sum_congr rfl fun k _ => hent k]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp only [Prod.fst_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij]
      · rw [Prod.snd_sum]
        have hu := congrFun (congrFun (Unitary.mem_iff.mp w.2).1 i) j
        rw [Matrix.mul_apply] at hu
        simp only [Prod.snd_mul]
        have hrhs : (eL ((1 : Mat m (Unitization ℂ L)) i j)).2 = (1 : Mat m L) i j := by
          by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
        rw [hrhs]
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hu
    · apply hinj
      change eL ((W * star W) i j) = eL ((1 : Mat m (Unitization ℂ L)) i j)
      rw [Matrix.mul_apply, map_sum]
      have hent : ∀ k : Fin m,
          eL (W i k * star W k j) =
          (if i = k then (1 : ℂ) else 0, w.1 i k) *
            (if k = j then (1 : ℂ) else 0, star (w.1 j k)) := fun k => by
        rw [map_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, map_star]
        have h1 : star (eL (eL.symm (if j = k then (1 : ℂ) else 0, w.1 j k))) =
            (if k = j then (1 : ℂ) else 0, star (w.1 j k)) := by
          rw [eL.apply_symm_apply]; refine Prod.ext ?_ rfl
          by_cases h : j = k
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [h1, eL.apply_symm_apply]
      rw [Finset.sum_congr rfl fun k _ => hent k]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp only [Prod.fst_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij]
      · rw [Prod.snd_sum]
        have hu := congrFun (congrFun (Unitary.mem_iff.mp w.2).2 i) j
        rw [Matrix.mul_apply] at hu
        simp only [Prod.snd_mul]
        have hrhs : (eL ((1 : Mat m (Unitization ℂ L)) i j)).2 = (1 : Mat m L) i j := by
          by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
        rw [hrhs]
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hu⟩

private lemma mapMat4_conj_swap12 {L Q : Type*} [CStarAlgebra L] [CStarAlgebra Q]
    (π : L →⋆ₐ[ℂ] Q) (w3 : unitary (Mat 3 L)) (u : Q)
    (hπ_w3 : mapMat 3 π w3.1 = ![![u, 0, 0], ![0, star u, 0], ![0, 0, 1]]) :
    let σ : unitary (Mat 4 L) := ⟨fun i j => if i = Equiv.swap 1 2 j then 1 else 0, isUnitary_swap12 L⟩
    let w4 : unitary (Mat 4 L) := σ * unitaryDiagSum w3 (1 : unitary (Mat 1 L)) * star σ
    mapMat 4 π w4.1 = ![![u, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, star u, 0], ![0, 0, 0, 1]] := by
  intro σ w4
  have hsw : ∀ x : Fin 4, Equiv.swap (1 : Fin 4) 2 x = ![0, 2, 1, 3] x := by decide
  have hw3_ent : ∀ a b : Fin 3, π (w3.1 a b) = (![![u, 0, 0], ![0, star u, 0], ![0, 0, 1]] : Mat 3 Q) a b :=
    fun a b => congrFun (congrFun hπ_w3 a) b
  have hdiag : ∀ a b : Fin 4, π ((unitaryDiagSum w3 (1 : unitary (Mat 1 L))).1 a b) =
      (![![u, 0, 0, 0], ![0, star u, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] : Mat 4 Q) a b := by
    intro a b
    have hs0 : (finSumFinEquiv (m := 3) (n := 1)).symm (0 : Fin 4) = Sum.inl (0 : Fin 3) := by decide
    have hs1 : (finSumFinEquiv (m := 3) (n := 1)).symm (1 : Fin 4) = Sum.inl (1 : Fin 3) := by decide
    have hs2 : (finSumFinEquiv (m := 3) (n := 1)).symm (2 : Fin 4) = Sum.inl (2 : Fin 3) := by decide
    have hs3 : (finSumFinEquiv (m := 3) (n := 1)).symm (3 : Fin 4) = Sum.inr (0 : Fin 1) := by decide
    fin_cases a <;> fin_cases b <;>
      simp [unitaryDiagSum, diagSum, rectDiagSum, Matrix.reindex_apply, hs0, hs1, hs2, hs3, hw3_ent]
  have hσπ : ∀ a b, π (σ.1 a b) = if a = ![0, 2, 1, 3] b then 1 else 0 := fun a b => by
    rw [← hsw b]; by_cases h : a = Equiv.swap 1 2 b <;> simp [σ, h]
  refine Matrix.ext fun i j => ?_
  change π ((σ.1 * (unitaryDiagSum w3 (1 : unitary (Mat 1 L))).1 * star σ.1) i j) = _
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    map_sum, map_mul, map_star, hσπ, hdiag]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]

private lemma unitaryMapMat_liftSplit_eq {L Q : Type*} [CStarAlgebra L] [CStarAlgebra Q]
    (π : L →⋆ₐ[ℂ] Q) (w4 : unitary (Mat 4 L)) (uQ : unitary Q)
    (hπ_w4 : mapMat 4 π w4.1 =
      ![![uQ.1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, star uQ.1, 0], ![0, 0, 0, 1]]) :
    let eL := K0.unitizationSplitEquiv L
    let eQ := K0.unitizationSplitEquiv Q
    let u_lift : unitary (Mat 1 (Unitization ℂ Q)) :=
      ⟨Matrix.of fun _ _ => eQ.symm (1, uQ.1), by
        constructor <;> refine Matrix.ext fun i j => ?_
        · rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← map_star, ← map_mul]
          have h1 : star ((1 : ℂ), uQ.1) * (1, uQ.1) = (1 : ℂ × Q) :=
            Prod.ext (by simp) (Unitary.mem_iff.mp uQ.2).1
          rw [h1, map_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
        · rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← map_star, ← map_mul]
          have h1 : ((1 : ℂ), uQ.1) * star ((1 : ℂ), uQ.1) = (1 : ℂ × Q) :=
            Prod.ext (by simp) (Unitary.mem_iff.mp uQ.2).2
          rw [h1, map_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]⟩
    let u2 : unitary (Mat 2 (Unitization ℂ Q)) :=
      unitaryDiagSum u_lift (1 : unitary (Mat 1 (Unitization ℂ Q)))
    unitaryMapMat (Unitization.starMap π.toNonUnitalStarAlgHom) (liftSplitUnitaryMat L eL w4) =
      unitaryDiagSum u2 (star u2) := by
  intro eL eQ u_lift u2
  apply Subtype.ext; refine Matrix.ext fun i j => ?_
  have hinj : ∀ a b : Unitization ℂ Q, eQ a = eQ b → a = b := fun _ _ h => eQ.injective h
  apply hinj
  have hcomm : ∀ z : Unitization ℂ L,
      eQ (Unitization.starMap π.toNonUnitalStarAlgHom z) = ((eL z).1, π (eL z).2) := fun z => by
    cases z using Unitization.ind with
    | inl_add_inr c l =>
      have h1 : Unitization.starLift (NonUnitalStarAlgHom.id ℂ L) (Unitization.inl c + Unitization.inr l) =
          c • 1 + l := by
        rw [map_add, ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes,
          Algebra.algebraMap_eq_smul_one, starLift_inr_apply]; rfl
      have h2 : Unitization.starLift (NonUnitalStarAlgHom.id ℂ Q) (Unitization.inl c + Unitization.inr (π l)) =
          c • 1 + π l := by
        rw [map_add, ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes,
          Algebra.algebraMap_eq_smul_one, starLift_inr_apply]; rfl
      have hmap : Unitization.starMap π.toNonUnitalStarAlgHom (Unitization.inl c + Unitization.inr l) =
          Unitization.inl c + Unitization.inr (π l) := by
        rw [map_add, ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes, Unitization.starMap_inr,
          Unitization.algebraMap_eq_inl]; rfl
      rw [hmap]
      refine Prod.ext (by change (Unitization.inl c + Unitization.inr (π l)).fst =
            (Unitization.inl c + Unitization.inr l).fst; simp)
        (by change Unitization.starLift (NonUnitalStarAlgHom.id ℂ Q) (Unitization.inl c + Unitization.inr (π l)) =
              π (Unitization.starLift (NonUnitalStarAlgHom.id ℂ L) (Unitization.inl c + Unitization.inr l))
            rw [h1, h2, map_add, map_smul, map_one])
  change eQ (Unitization.starMap π.toNonUnitalStarAlgHom
      (eL.symm (if i = j then 1 else 0, (w4.1 : Mat 4 L) i j))) =
    eQ ((unitaryDiagSum u2 (star u2)).1 i j)
  rw [hcomm, eL.apply_symm_apply]
  have hπij : π (w4.1 i j) =
      (![![uQ.1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, star uQ.1, 0], ![0, 0, 0, 1]] : Mat 4 Q) i j :=
    congrFun (congrFun hπ_w4 i) j
  rw [hπij]
  have hs20 : (finSumFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = Sum.inl (0 : Fin 2) := by decide
  have hs21 : (finSumFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = Sum.inl (1 : Fin 2) := by decide
  have hs22 : (finSumFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = Sum.inr (0 : Fin 2) := by decide
  have hs23 : (finSumFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = Sum.inr (1 : Fin 2) := by decide
  have hs10 : (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = Sum.inl (0 : Fin 1) := by decide
  have hs11 : (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = Sum.inr (0 : Fin 1) := by decide
  fin_cases i <;> fin_cases j <;>
    simp [u2, u_lift, unitaryDiagSum, diagSum, rectDiagSum, Matrix.reindex_apply,
      hs20, hs21, hs22, hs23, hs10, hs11,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, map_star,
      Prod.star_def, star_one, eQ.apply_symm_apply, map_one, map_zero]

private lemma indexMap_hπ_w3 {L Q : Type*} [CStarAlgebra L] [CStarAlgebra Q]
    (π : L →⋆ₐ[ℂ] Q) (β₀ β₁ P₀ Q₀ : L)
    (hβ0_iso' : star β₀ * β₀ = 1) (hβ0_rng' : β₀ * star β₀ = P₀)
    (hβ1_iso' : star β₁ * β₁ = 1) (_hβ1_rng' : β₁ * star β₁ = Q₀)
    (hP0_proj : IsStarProjection P₀) (hπ_PQ : π P₀ = π Q₀)
    (h1mP_β0 : (1 - P₀) * β₀ = 0) (hβ0_1mP : star β₀ * (1 - P₀) = 0)
    (h1mQ_β1 : (1 - Q₀) * β₁ = 0) (hβ1_1mQ : star β₁ * (1 - Q₀) = 0)
    (A_u B_u : unitary (Mat 3 L))
    (hA_eq : A_u.1 = ![![1, 0, 0], ![0, β₀, 1 - P₀], ![0, 0, star β₀]])
    (hB_eq : B_u.1 =
      let W₀M : Mat 2 L := ![![β₀, 1 - P₀], ![0, star β₀]]
      let W₁M : Mat 2 L := ![![star β₁, 0], ![1 - Q₀, β₁]]
      ![![(W₁M * W₀M) 0 0, (W₁M * W₀M) 0 1, 0],
        ![(W₁M * W₀M) 1 0, (W₁M * W₀M) 1 1, 0],
        ![0, 0, 1]]) :
    mapMat 3 π (A_u⁻¹ * B_u * A_u).1 =
      ![![π (star β₁ * β₀), 0, 0], ![0, star (π (star β₁ * β₀)), 0], ![0, 0, 1]] := by
  let S' := star β₁ * β₀
  let W₀M : Mat 2 L := ![![β₀, 1 - P₀], ![0, star β₀]]
  let W₁M : Mat 2 L := ![![star β₁, 0], ![1 - Q₀, β₁]]
  have h1m : π (1 - P₀) = π (1 - Q₀) := by rw [map_sub, map_sub, hπ_PQ]
  have hS : π S' = π (star β₁) * π β₀ := map_mul π (star β₁) β₀
  have hS' : star (π S') = π (star β₀) * π β₁ := by rw [hS, star_mul, map_star, map_star, star_star]
  have hb1p : π (star β₁) * π (1 - P₀) = 0 := by rw [h1m, ← map_mul, hβ1_1mQ, map_zero]
  have hqb0 : π (1 - Q₀) * π β₀ = 0 := by rw [← h1m, ← map_mul, h1mP_β0, map_zero]
  have hp0b1 : π (1 - P₀) * π β₁ = 0 := by rw [h1m, ← map_mul, h1mQ_β1, map_zero]
  have hb0p : π (star β₀) * π (1 - P₀) = 0 := by rw [← map_mul, hβ0_1mP, map_zero]
  have h1mp_b0 : π (1 - P₀) * π β₀ = 0 := by rw [← map_mul, h1mP_β0, map_zero]
  have hb0p' : π (star β₀) * (1 - π P₀) = 0 := by rwa [map_sub, map_one] at hb0p
  have hp0b1' : (1 - π P₀) * π β₁ = 0 := by rwa [map_sub, map_one] at hp0b1
  have h1mp_sq : π (1 - P₀) * π (1 - P₀) = π (1 - P₀) := by
    rw [← map_mul, hP0_proj.one_sub.isIdempotentElem.eq]
  have h1mp_sq' : (1 - π P₀) * (1 - π P₀) = 1 - π P₀ := by rwa [map_sub, map_one] at h1mp_sq
  have hb0_b0s : π β₀ * π (star β₀) = π P₀ := by rw [← map_mul, hβ0_rng']
  have hb1_b0s : π (β₁ * star β₀) * π β₀ = π β₁ := by
    rw [← map_mul, mul_assoc, hβ0_iso', mul_one]
  have hb1_b0s_1mp : π (β₁ * star β₀) * π (1 - P₀) = 0 := by
    rw [← map_mul, mul_assoc, hβ0_1mP, mul_zero, map_zero]
  have hW1W0 : ∀ i j : Fin 2, π ((W₁M * W₀M) i j) =
      (![![π S', 0], ![0, π (β₁ * star β₀) + π (1 - P₀)]] : Mat 2 Q) i j := fun i j => by
    have hmul : (W₁M * W₀M) i j = ∑ r : Fin 2, W₁M i r * W₀M r j := Matrix.mul_apply
    rw [hmul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [W₁M, W₀M, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, map_mul, mul_zero, zero_mul, add_zero, zero_add, map_zero,
        hS.symm, hb1p, hqb0, h1m.symm, h1mp_b0, h1mp_sq, add_comm]
  have hA_pi : mapMat 3 π A_u.1 =
      ![![1, 0, 0], ![0, π β₀, π (1 - P₀)], ![0, 0, π (star β₀)]] := Matrix.ext fun i j => by
    change π (A_u.1 i j) = (![![1, 0, 0], ![0, π β₀, π (1 - P₀)], ![0, 0, π (star β₀)]] : Mat 3 Q) i j
    rw [hA_eq]; fin_cases i <;> fin_cases j <;> simp [map_one, map_zero]
  have hAinv_pi : mapMat 3 π (A_u⁻¹).1 =
      ![![1, 0, 0], ![0, π (star β₀), 0], ![0, π (1 - P₀), π β₀]] := Matrix.ext fun i j => by
    change π ((star A_u.1) i j) = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, map_star, hA_eq]
    fin_cases i <;> fin_cases j <;>
      simp [map_one, map_zero, ← map_star, hP0_proj.one_sub.isSelfAdjoint.star_eq,
        hP0_proj.isSelfAdjoint.star_eq]
  have hB_pi : mapMat 3 π B_u.1 =
      ![![π S', 0, 0], ![0, π (β₁ * star β₀) + π (1 - P₀), 0], ![0, 0, 1]] := Matrix.ext fun i j => by
    change π (B_u.1 i j) = (![![π S', 0, 0], ![0, π (β₁ * star β₀) + π (1 - P₀), 0], ![0, 0, 1]] : Mat 3 Q) i j
    rw [hB_eq]; dsimp only
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        map_one, map_zero]
    all_goals first | rfl | exact hW1W0 _ _
  let M_B : Mat 3 Q := ![![π S', 0, 0], ![0, π (β₁ * star β₀) + π (1 - P₀), 0], ![0, 0, 1]]
  let M_A : Mat 3 Q := ![![1, 0, 0], ![0, π β₀, π (1 - P₀)], ![0, 0, π (star β₀)]]
  let M_Ai : Mat 3 Q := ![![1, 0, 0], ![0, π (star β₀), 0], ![0, π (1 - P₀), π β₀]]
  let M_BA : Mat 3 Q := ![![π S', 0, 0], ![0, π β₁, π (1 - P₀)], ![0, 0, π (star β₀)]]
  have hBA : mapMat 3 π B_u.1 * mapMat 3 π A_u.1 = M_BA := by
    rw [hB_pi, hA_pi]; refine Matrix.ext fun i j => ?_
    have hmul : (M_B * M_A) i j = ∑ r : Fin 3, M_B i r * M_A r j := Matrix.mul_apply
    change (M_B * M_A) i j = M_BA i j
    rw [hmul, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [M_B, M_A, M_BA, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
        add_mul, hb1_b0s, h1mp_b0, hb1_b0s_1mp, h1mp_sq]
  change mapMat 3 π ((A_u⁻¹).1 * B_u.1 * A_u.1) = _
  rw [map_mul, map_mul, mul_assoc, hBA, hAinv_pi]
  refine Matrix.ext fun i j => ?_
  have hmul : (M_Ai * M_BA) i j = ∑ r : Fin 3, M_Ai i r * M_BA r j := Matrix.mul_apply
  change (M_Ai * M_BA) i j = _
  rw [hmul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [M_Ai, M_BA, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
      hS', hb0p, hp0b1, h1mp_sq, hb0_b0s, map_sub, map_one, hb0p', hp0b1', h1mp_sq', sub_add_cancel]
  all_goals first | rfl | exact hS'.symm

private lemma indexMap_hA1 {L : Type*} [Ring L] [StarRing L]
    (β₀ P₀ : L) (hβ0_iso' : star β₀ * β₀ = 1) (hP0_proj : IsStarProjection P₀)
    (h1mP_β0 : (1 - P₀) * β₀ = 0) (hβ0_1mP : star β₀ * (1 - P₀) = 0)
    (A_u : unitary (Mat 3 L))
    (hA_eq : A_u.1 = ![![1, 0, 0], ![0, β₀, 1 - P₀], ![0, 0, star β₀]]) :
    A_u.1 * (Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] : Mat 3 L) * star A_u.1 =
      (Matrix.of ![![1, 0, 0], ![0, 1 - P₀, 0], ![0, 0, 1]] : Mat 3 L) := by
  let D3 : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  let P3 : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 1 - P₀, 0], ![0, 0, 1]]
  have hAD : A_u.1 * D3 = (Matrix.of ![![1, 0, 0], ![0, 0, 1 - P₀], ![0, 0, star β₀]] : Mat 3 L) := by
    refine Matrix.ext fun r c => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three, hA_eq]
    fin_cases r <;> fin_cases c <;> simp [D3]
  have hAs : star A_u.1 = (Matrix.of ![![1, 0, 0], ![0, star β₀, 0], ![0, 1 - P₀, β₀]] : Mat 3 L) :=
    Matrix.ext fun r c => by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hA_eq]
      fin_cases r <;> fin_cases c <;>
        simp [star_one, hP0_proj.one_sub.isSelfAdjoint.star_eq] <;>
        exact star_zero L
  change (A_u.1 * D3) * star A_u.1 = P3
  rw [hAD, hAs]
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;>
    simp [P3, hβ0_iso', hP0_proj.one_sub.isIdempotentElem.eq, h1mP_β0, hβ0_1mP]

private lemma indexMap_hp0_map {I L : Type*} [NonUnitalCStarAlgebra I] [CStarAlgebra L]
    (ι : I →⋆ₙₐ[ℂ] L) (w4 : unitary (Mat 4 L))
    (D : Mat 4 ℂ)
    (hD_eq : D = ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
    (K_ent : Fin 4 → Fin 4 → I)
    (hK_ent : ∀ i j, ι (K_ent i j) =
      (w4.1 * (Matrix.of fun a b => algebraMap ℂ L (D a b) : Mat 4 L) * star w4.1) i j - algebraMap ℂ L (D i j)) :
    let eL := K0.unitizationSplitEquiv L
    let w_tilde := liftSplitUnitaryMat L eL w4
    let p0 : Mat 4 (Unitization ℂ I) := fun i j => Unitization.inl (D i j) + Unitization.inr (K_ent i j)
    mapMat 4 (Unitization.starMap ι) p0 =
      w_tilde.1 * diagSum (1 : Mat 2 (Unitization ℂ L)) (0 : Mat 2 (Unitization ℂ L)) * star w_tilde.1 := by
  intro eL w_tilde p0
  let D_L : Mat 4 L := fun a b => algebraMap ℂ L (D a b)
  let R : Mat 4 L := w4.1 * D_L * star w4.1
  have hcomm_K : ∀ z : Unitization ℂ I,
      eL (Unitization.starMap ι z) = (z.fst, algebraMap ℂ L z.fst + ι z.snd) := fun z => by
    cases z using Unitization.ind with
    | inl_add_inr c k =>
      have h1 : Unitization.starLift (NonUnitalStarAlgHom.id ℂ L)
          (Unitization.inl c + Unitization.inr (ι k)) = algebraMap ℂ L c + ι k := by
        rw [map_add, ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes, starLift_inr_apply]; rfl
      have hmap : Unitization.starMap ι (Unitization.inl c + Unitization.inr k) =
          Unitization.inl c + Unitization.inr (ι k) := by
        rw [map_add, ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes, Unitization.starMap_inr,
          Unitization.algebraMap_eq_inl]
      rw [hmap]
      refine Prod.ext (by change (Unitization.inl c + Unitization.inr (ι k)).fst =
            (Unitization.inl c + Unitization.inr k).fst; simp)
        (by change Unitization.starLift (NonUnitalStarAlgHom.id ℂ L)
              (Unitization.inl c + Unitization.inr (ι k)) = _
            rw [h1]; simp)
  have hs20 : (finSumFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = Sum.inl (0 : Fin 2) := by decide
  have hs21 : (finSumFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = Sum.inl (1 : Fin 2) := by decide
  have hs22 : (finSumFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = Sum.inr (0 : Fin 2) := by decide
  have hs23 : (finSumFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = Sum.inr (1 : Fin 2) := by decide
  have hD1 : ∀ a b : Fin 4,
      (eL (diagSum (1 : Mat 2 (Unitization ℂ L)) (0 : Mat 2 (Unitization ℂ L)) a b)).1 = D a b := fun a b => by
    subst hD_eq
    fin_cases a <;> fin_cases b <;>
      simp [eL, K0.unitizationSplitEquiv, diagSum, rectDiagSum, Matrix.reindex_apply,
        hs20, hs21, hs22, hs23, Matrix.one_apply]
  have hD2 : ∀ a b : Fin 4,
      (eL (diagSum (1 : Mat 2 (Unitization ℂ L)) (0 : Mat 2 (Unitization ℂ L)) a b)).2 = D_L a b := fun a b => by
    subst hD_eq
    fin_cases a <;> fin_cases b <;>
      simp [eL, K0.unitizationSplitEquiv, diagSum, rectDiagSum, Matrix.reindex_apply,
        hs20, hs21, hs22, hs23, D_L, Matrix.one_apply, map_one, map_zero]
  have hw_ent : ∀ a b : Fin 4, eL (w_tilde.1 a b) = (if a = b then (1 : ℂ) else 0, w4.1 a b) := fun a b =>
    eL.apply_symm_apply _
  refine Matrix.ext fun i j => ?_
  have hinj_eL : ∀ a b : Unitization ℂ L, eL a = eL b → a = b := fun _ _ h => eL.injective h
  apply hinj_eL
  rw [show (mapMat 4 (Unitization.starMap ι) p0) i j = Unitization.starMap ι (p0 i j) from rfl, hcomm_K]
  have hp0_val : ((p0 i j).fst, algebraMap ℂ L (p0 i j).fst + ι (p0 i j).snd) = (D i j, R i j) := by
    refine Prod.ext (by simp [p0]) ?_
    change algebraMap ℂ L (Unitization.inl (D i j) + Unitization.inr (K_ent i j)).fst +
      ι (Unitization.inl (D i j) + Unitization.inr (K_ent i j)).snd = R i j
    simp only [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
      Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add, hK_ent i j]
    exact add_sub_cancel _ _
  rw [hp0_val]
  let D_t : Mat 4 (Unitization ℂ L) := diagSum (1 : Mat 2 (Unitization ℂ L)) (0 : Mat 2 (Unitization ℂ L))
  have hrhs_exp : eL ((w_tilde.1 * D_t * star w_tilde.1) i j) =
      ∑ a : Fin 4, ∑ b : Fin 4, eL (w_tilde.1 i b) * eL (D_t b a) * star (eL (w_tilde.1 j a)) := by
    have hmul : (w_tilde.1 * D_t * star w_tilde.1) i j =
        ∑ a : Fin 4, ∑ b : Fin 4, w_tilde.1 i b * D_t b a * star (w_tilde.1 j a) := by
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [hmul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_mul, map_star]
  rw [hrhs_exp]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    have hfst_term : ∀ a b : Fin 4,
        (eL (w_tilde.1 i b) * eL (D_t b a) * star (eL (w_tilde.1 j a))).1 =
        (if i = b then (1 : ℂ) else 0) * D b a * star (if j = a then (1 : ℂ) else 0) := fun a b => by
      rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_star, hw_ent i b, hw_ent j a, hD1 b a]
    simp only [Prod.fst_sum, hfst_term, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    subst hD_eq; fin_cases i <;> fin_cases j <;> simp
  · rw [Prod.snd_sum]
    dsimp only
    have hR_def : R i j = ∑ a : Fin 4, ∑ b : Fin 4, w4.1 i b * D_L b a * star (w4.1 j a) := by
      simp only [R, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [hR_def]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_star, hw_ent i b, hw_ent j a, hD2 b a]

private lemma indexMap_hL_diff_lift {I L : Type v} [NonUnitalCStarAlgebra I] [CStarAlgebra L]
    {ι : I →⋆ₙₐ[ℂ] L} (hι : IdealEmbedding ι)
    (D : Mat 4 ℂ) (R D_L : Mat 4 L)
    (hD_L : D_L = fun i j => algebraMap ℂ L (D i j))
    (hR_proj : IsStarProjection R) (hD_proj : IsStarProjection D_L)
    (hRD_K : ∀ i j, R i j - D_L i j ∈ Set.range ι)
    (K_ent : Fin 4 → Fin 4 → I)
    (hK_ent : ∀ i j, ι (K_ent i j) = R i j - D_L i j)
    (p0 : Mat 4 (Unitization ℂ I))
    (hp0_def : p0 = fun i j => Unitization.inl (D i j) + Unitization.inr (K_ent i j))
    (hp0_proj : IsStarProjection p0) :
    K0.classOfSubScalar p0 hp0_proj =
      DoubleAlg.diffK0 hι R D_L hR_proj hD_proj hRD_K := by
  let ψL : Unitization ℂ I →⋆ₐ[ℂ] L := Unitization.starLift ι
  have hcomm_L : ∀ k : I, ψL (Unitization.inr k) = ι k := starLift_inr_apply ι
  have hmem0 : ∀ i j : Fin 4,
      p0 i j - mapMat 4 (unitizationScalarHom I) p0 i j ∈
        Set.range (Unitization.inrNonUnitalStarAlgHom ℂ I) := fun i j => by
    refine ⟨(p0 i j).snd, ?_⟩
    cases h : p0 i j using Unitization.ind with
    | inl_add_inr c k =>
      simp [h, mapMat_apply, unitizationScalarHom_apply]
  have hnat := DoubleAlg.diffK0_naturality (idealEmbedding_unitization I) hι
    (NonUnitalStarAlgHom.id ℂ I) ψL hcomm_L
    p0 (mapMat 4 (unitizationScalarHom I) p0) hp0_proj
    (IsStarProjection.map hp0_proj (mapMat 4 (unitizationScalarHom I))) hmem0
  rw [DoubleAlg.diffK0_unitization_eq, K0.map_id] at hnat
  refine hnat.trans ?_
  have hmapR : mapMat 4 ψL p0 = R := Matrix.ext fun i j => by
    change ψL (p0 i j) = R i j
    rw [hp0_def]; dsimp only
    rw [map_add, ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes, hcomm_L, hK_ent i j]
    have hd : algebraMap ℂ L (D i j) = D_L i j := (congrFun (congrFun hD_L i) j).symm
    rw [hd, add_sub_cancel]
  have hmapD : mapMat 4 ψL (mapMat 4 (unitizationScalarHom I) p0) = D_L := Matrix.ext fun i j => by
    change ψL (unitizationScalarHom I (p0 i j)) = D_L i j
    rw [hp0_def]; dsimp only
    rw [hD_L]; dsimp only
    simp [unitizationScalarHom_apply, map_add]
    rw [← Unitization.algebraMap_eq_inl, AlgHomClass.commutes]
  have hcongr : ∀ (R₁ R₂ D₁ D₂ : Mat 4 L)
      (hR₁ : IsStarProjection R₁) (hR₂ : IsStarProjection R₂)
      (hD₁ : IsStarProjection D₁) (hD₂ : IsStarProjection D₂)
      (h₁ : ∀ i j, R₁ i j - D₁ i j ∈ Set.range ι) (h₂ : ∀ i j, R₂ i j - D₂ i j ∈ Set.range ι),
      R₁ = R₂ → D₁ = D₂ →
      DoubleAlg.diffK0 hι R₁ D₁ hR₁ hD₁ h₁ = DoubleAlg.diffK0 hι R₂ D₂ hR₂ hD₂ h₂ := by
    rintro R₁ _ D₁ _ _ _ _ _ _ _ rfl rfl; rfl
  exact hcongr _ _ _ _ _ _ _ _ _ _ hmapR hmapD

private lemma indexMap_hσD {L : Type v} [CStarAlgebra L]
    (σ : unitary (Mat 4 L))
    (hσ_eq : σ.1 = fun i j : Fin 4 => if i = Equiv.swap 1 2 j then (1 : L) else 0)
    (D : Mat 4 ℂ)
    (hD_eq : D = ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
    (D_L : Mat 4 L) (hD_L : D_L = fun i j => algebraMap ℂ L (D i j))
    (D3 : Mat 3 L) (hD3_eq : D3 = ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]]) :
    star σ.1 * D_L * σ.1 = diagSum D3 (0 : Mat 1 L) := by
  have hs30 : (finSumFinEquiv (m := 3) (n := 1)).symm (0 : Fin 4) = Sum.inl (0 : Fin 3) := by decide
  have hs31 : (finSumFinEquiv (m := 3) (n := 1)).symm (1 : Fin 4) = Sum.inl (1 : Fin 3) := by decide
  have hs32 : (finSumFinEquiv (m := 3) (n := 1)).symm (2 : Fin 4) = Sum.inl (2 : Fin 3) := by decide
  have hs33 : (finSumFinEquiv (m := 3) (n := 1)).symm (3 : Fin 4) = Sum.inr (0 : Fin 1) := by decide
  have hsw : ∀ x : Fin 4, Equiv.swap (1 : Fin 4) 2 x = ![0, 2, 1, 3] x := by decide
  have hσ_ent : ∀ a b : Fin 4, σ.1 a b = if a = ![0, 2, 1, 3] b then 1 else 0 := fun a b => by
    rw [hσ_eq]; dsimp only; rw [hsw]
  have hD_ent : ∀ a b : Fin 4, D_L a b =
      (![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] : Mat 4 L) a b := fun a b => by
    rw [hD_L, hD_eq]; fin_cases a <;> fin_cases b <;> simp [map_one, map_zero]
  have h1 : star σ.1 * D_L =
      (Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]] : Mat 4 L) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_apply, hσ_ent, hD_ent]
    fin_cases i <;> fin_cases j <;> simp [star_one] <;> exact star_zero L
  rw [h1]; refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [hσ_ent]
  fin_cases i <;> fin_cases j <;>
    simp [diagSum, rectDiagSum, Matrix.reindex_apply, hs30, hs31, hs32, hs33, hD3_eq,
      Matrix.fromBlocks]

private lemma indexMap_hR_σ {L : Type v} [CStarAlgebra L]
    (w3 : unitary (Mat 3 L)) (σ : unitary (Mat 4 L))
    (D_L R : Mat 4 L) (D3 : Mat 3 L)
    (w4 : unitary (Mat 4 L)) (hw4_eq : w4.1 = σ.1 * (unitaryDiagSum w3 (1 : unitary (Mat 1 L))).1 * star σ.1)
    (hR_eq : R = w4.1 * D_L * star w4.1)
    (hσD : star σ.1 * D_L * σ.1 = diagSum D3 (0 : Mat 1 L)) :
    R = σ.1 * diagSum (w3.1 * D3 * star w3.1) (0 : Mat 1 L) * star σ.1 := by
  let W : Mat 4 L := diagSum w3.1 (1 : Mat 1 L)
  have hw4' : w4.1 = σ.1 * W * star σ.1 := hw4_eq
  have hstW : star W = diagSum (star w3.1) (1 : Mat 1 L) := by
    change (rectDiagSum w3.1 (1 : Mat 1 L))ᴴ = _
    rw [rectDiagSum_conjTranspose]; simp [diagSum, Matrix.star_eq_conjTranspose]
  have hW_conj : W * diagSum D3 (0 : Mat 1 L) * star W =
      diagSum (w3.1 * D3 * star w3.1) (0 : Mat 1 L) := by
    rw [hstW, ← diagSum_mul, ← diagSum_mul, mul_zero, zero_mul]
  have hst : star w4.1 = σ.1 * star W * star σ.1 := by
    rw [hw4']
    change (σ.1 * W * σ.1ᴴ)ᴴ = σ.1 * Wᴴ * σ.1ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hR_eq, hst, hw4']
  calc σ.1 * W * star σ.1 * D_L * (σ.1 * star W * star σ.1)
      = σ.1 * (W * (star σ.1 * D_L * σ.1) * star W) * star σ.1 := by
        simp only [Matrix.mul_assoc]
    _ = σ.1 * diagSum (w3.1 * D3 * star w3.1) (0 : Mat 1 L) * star σ.1 := by
        rw [hσD, hW_conj]

private lemma indexMap_hsteps {I L : Type v} [NonUnitalCStarAlgebra I] [CStarAlgebra L]
    {ι : I →⋆ₙₐ[ℂ] L} (hι : IdealEmbedding ι)
    (P₀ Q₀ : L) (hP0_proj : IsStarProjection P₀) (hQ0_proj : IsStarProjection Q₀)
    (hPQ_K : P₀ - Q₀ ∈ Set.range ι)
    (A_u w3 : unitary (Mat 3 L)) (σ : unitary (Mat 4 L))
    (hσ_eq : σ.1 = fun i j : Fin 4 => if i = Equiv.swap 1 2 j then (1 : L) else 0)
    (D : Mat 4 ℂ)
    (hD_eq : D = ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
    (D_L R : Mat 4 L) (hD_L : D_L = fun i j => algebraMap ℂ L (D i j))
    (w4 : unitary (Mat 4 L)) (hw4_eq : w4.1 = σ.1 * (unitaryDiagSum w3 (1 : unitary (Mat 1 L))).1 * star σ.1)
    (hR_eq : R = w4.1 * D_L * star w4.1)
    (hR_proj : IsStarProjection R) (hD_proj : IsStarProjection D_L)
    (hRD_K : ∀ i j, R i j - D_L i j ∈ Set.range ι)
    (hA1 : A_u.1 * (Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] : Mat 3 L) * star A_u.1 =
      (Matrix.of ![![1, 0, 0], ![0, 1 - P₀, 0], ![0, 0, 1]] : Mat 3 L))
    (hconj_A : A_u.1 * (w3.1 * (Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] : Mat 3 L) * star w3.1) * star A_u.1 =
      (Matrix.of ![![1, 0, 0], ![0, 1 - Q₀, 0], ![0, 0, 1]] : Mat 3 L)) :
    DoubleAlg.diffK0 hι R D_L hR_proj hD_proj hRD_K =
      DoubleAlg.diffK0 hι (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) (Matrix.of fun (_ _ : Fin 1) => 1 - P₀)
        (isStarProjection_mat1 hQ0_proj.one_sub)
        (isStarProjection_mat1 hP0_proj.one_sub)
        (fun _ _ => by obtain ⟨k, hk⟩ := hPQ_K; exact ⟨k, by rw [hk]; dsimp only [Matrix.of_apply]; abel⟩) := by
  let D3 : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  let M3Q : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 1 - Q₀, 0], ![0, 0, 1]]
  let M3P : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 1 - P₀, 0], ![0, 0, 1]]
  have hs20 : (finSumFinEquiv (m := 2) (n := 1)).symm (0 : Fin 3) = Sum.inl (0 : Fin 2) := by decide
  have hs21 : (finSumFinEquiv (m := 2) (n := 1)).symm (1 : Fin 3) = Sum.inl (1 : Fin 2) := by decide
  have hs22 : (finSumFinEquiv (m := 2) (n := 1)).symm (2 : Fin 3) = Sum.inr (0 : Fin 1) := by decide
  have hs10 : (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = Sum.inl (0 : Fin 1) := by decide
  have hs11 : (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = Sum.inr (0 : Fin 1) := by decide
  have hσD : star σ.1 * D_L * σ.1 = diagSum D3 (0 : Mat 1 L) :=
    indexMap_hσD σ hσ_eq D hD_eq D_L hD_L D3 rfl
  have hR_σ : R = σ.1 * diagSum (w3.1 * D3 * star w3.1) (0 : Mat 1 L) * star σ.1 :=
    indexMap_hR_σ w3 σ D_L R D3 w4 hw4_eq hR_eq hσD
  have hD_σ : D_L = σ.1 * diagSum D3 (0 : Mat 1 L) * star σ.1 := by
    calc D_L = (σ.1 * star σ.1) * D_L * (σ.1 * star σ.1) := by
          rw [(Unitary.mem_iff.mp σ.2).2, one_mul, mul_one]
      _ = σ.1 * (star σ.1 * D_L * σ.1) * star σ.1 := by simp only [mul_assoc]
      _ = _ := by rw [hσD]
  have hD3_proj : IsStarProjection D3 :=
    { isIdempotentElem := Matrix.ext fun i j => by
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [D3]
      isSelfAdjoint := Matrix.ext fun i j => by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        fin_cases i <;> fin_cases j <;> simp [D3, star_one] <;> exact star_zero L }
  have hM3Q_proj : IsStarProjection M3Q := by
    rw [show M3Q = A_u.1 * (w3.1 * D3 * star w3.1) * star A_u.1 from hconj_A.symm]
    exact isStarProjection_conj_unitary (isStarProjection_conj_unitary hD3_proj w3) A_u
  have hM3P_proj : IsStarProjection M3P := by
    rw [show M3P = A_u.1 * D3 * star A_u.1 from hA1.symm]
    exact isStarProjection_conj_unitary hD3_proj A_u
  have h1PQ_K : ∀ _ _ : Fin 1, (1 - Q₀) - (1 - P₀) ∈ Set.range ι := fun _ _ => by
    obtain ⟨k, hk⟩ := hPQ_K; exact ⟨k, by rw [hk]; abel⟩
  have hM3_K : ∀ i j : Fin 3, M3Q i j - M3P i j ∈ Set.range ι := fun i j => by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [M3Q, M3P]⟩
    · exact ⟨0, by simp [M3Q, M3P]⟩
    · exact ⟨0, by simp [M3Q, M3P]⟩
    · exact ⟨0, by simp [M3Q, M3P]⟩
    · exact h1PQ_K 0 0
    · exact ⟨0, by simp [M3Q, M3P]⟩
    · exact ⟨0, by simp [M3Q, M3P]⟩
    · exact ⟨0, by simp [M3Q, M3P]⟩
    · exact ⟨0, by simp [M3Q, M3P]⟩
  have h1mQ_proj : IsStarProjection (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) :=
    isStarProjection_mat1 hQ0_proj.one_sub
  have h1mP_proj : IsStarProjection (Matrix.of fun (_ _ : Fin 1) => 1 - P₀) :=
    isStarProjection_mat1 hP0_proj.one_sub
  have hcongr3 : ∀ (X₁ X₂ Y₁ Y₂ : Mat 3 L)
      (hX₁ : IsStarProjection X₁) (hX₂ : IsStarProjection X₂)
      (hY₁ : IsStarProjection Y₁) (hY₂ : IsStarProjection Y₂)
      (h₁ : ∀ i j, X₁ i j - Y₁ i j ∈ Set.range ι) (h₂ : ∀ i j, X₂ i j - Y₂ i j ∈ Set.range ι),
      X₁ = X₂ → Y₁ = Y₂ →
      DoubleAlg.diffK0 hι X₁ Y₁ hX₁ hY₁ h₁ = DoubleAlg.diffK0 hι X₂ Y₂ hX₂ hY₂ h₂ := by
    rintro X₁ _ Y₁ _ _ _ _ _ _ _ rfl rfl; rfl
  have hcongr4 : ∀ (X₁ X₂ Y₁ Y₂ : Mat 4 L)
      (hX₁ : IsStarProjection X₁) (hX₂ : IsStarProjection X₂)
      (hY₁ : IsStarProjection Y₁) (hY₂ : IsStarProjection Y₂)
      (h₁ : ∀ i j, X₁ i j - Y₁ i j ∈ Set.range ι) (h₂ : ∀ i j, X₂ i j - Y₂ i j ∈ Set.range ι),
      X₁ = X₂ → Y₁ = Y₂ →
      DoubleAlg.diffK0 hι X₁ Y₁ hX₁ hY₁ h₁ = DoubleAlg.diffK0 hι X₂ Y₂ hX₂ hY₂ h₂ := by
    rintro X₁ _ Y₁ _ _ _ _ _ _ _ rfl rfl; rfl
  have hsum_mem : ∀ {α : Type} (s : Finset α) (f : α → L),
      (∀ k ∈ s, f k ∈ Set.range ι) → ∑ k ∈ s, f k ∈ Set.range ι := by
    intro α s f hf; induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp⟩
    | cons a s ha ih =>
      rw [Finset.sum_cons]; obtain ⟨i₁, hi₁⟩ := hf a (Finset.mem_cons_self a s)
      obtain ⟨i₂, hi₂⟩ := ih fun k hk => hf k (Finset.mem_cons_of_mem hk)
      exact ⟨i₁ + i₂, by rw [map_add, hi₁, hi₂]⟩
  have hw3_K : ∀ i j : Fin 3, (w3.1 * D3 * star w3.1) i j - D3 i j ∈ Set.range ι := fun i j => by
    have hinv : w3.1 * D3 * star w3.1 - D3 = star A_u.1 * (M3Q - M3P) * A_u.1 := by
      calc w3.1 * D3 * star w3.1 - D3
          = (star A_u.1 * A_u.1) * (w3.1 * D3 * star w3.1 - D3) * (star A_u.1 * A_u.1) := by
              rw [(Unitary.mem_iff.mp A_u.2).1, one_mul, mul_one]
        _ = star A_u.1 * (A_u.1 * (w3.1 * D3 * star w3.1) * star A_u.1 - A_u.1 * D3 * star A_u.1) * A_u.1 := by
              simp only [mul_sub, sub_mul, mul_assoc]
        _ = star A_u.1 * (M3Q - M3P) * A_u.1 := by rw [hconj_A, hA1]
    rw [show (w3.1 * D3 * star w3.1) i j - D3 i j = (star A_u.1 * (M3Q - M3P) * A_u.1) i j from
      congrFun (congrFun hinv i) j]
    simp only [Matrix.mul_apply]
    refine hsum_mem Finset.univ (fun k => (∑ r : Fin 3, star A_u.1 i r * (M3Q - M3P) r k) * A_u.1 k j) fun k _ => ?_
    obtain ⟨l, hl⟩ := hsum_mem Finset.univ (fun r => star A_u.1 i r * (M3Q - M3P) r k) fun r _ => by
      obtain ⟨m, hm⟩ := hM3_K r k
      rw [Matrix.sub_apply, ← hm]
      exact hι.mul_left_mem (star A_u.1 i r) m
    rw [← hl]; exact hι.mul_right_mem l (A_u.1 k j)
  have hstep_σ : DoubleAlg.diffK0 hι R D_L hR_proj hD_proj hRD_K =
      DoubleAlg.diffK0 hι (w3.1 * D3 * star w3.1) D3
        (isStarProjection_conj_unitary hD3_proj w3) hD3_proj hw3_K := by
    have hdiag := DoubleAlg.diffK0_diagSum hι (w3.1 * D3 * star w3.1) D3
      (isStarProjection_conj_unitary hD3_proj w3) hD3_proj hw3_K
      (0 : Mat 1 L) (0 : Mat 1 L)
      (IsStarProjection.zero (R := Mat 1 L)) (IsStarProjection.zero (R := Mat 1 L))
      (fun _ _ => ⟨0, by simp⟩)
    rw [DoubleAlg.diffK0_self, add_zero] at hdiag
    have hdiag_K : ∀ i j : Fin 4,
        diagSum (w3.1 * D3 * star w3.1) (0 : Mat 1 L) i j - diagSum D3 (0 : Mat 1 L) i j ∈ Set.range ι :=
      fun i j => by
        have h1 : ∀ a b : Fin 4,
            diagSum (w3.1 * D3 * star w3.1) (0 : Mat 1 L) a b - diagSum D3 (0 : Mat 1 L) a b =
              match (finSumFinEquiv (m := 3) (n := 1)).symm a, (finSumFinEquiv (m := 3) (n := 1)).symm b with
              | Sum.inl r, Sum.inl c => (w3.1 * D3 * star w3.1) r c - D3 r c
              | _, _ => 0 := fun a b => by
          change Matrix.fromBlocks (w3.1 * D3 * star w3.1) 0 0 0 _ _ -
              Matrix.fromBlocks D3 0 0 0 _ _ = _
          cases (finSumFinEquiv (m := 3) (n := 1)).symm a <;>
            cases (finSumFinEquiv (m := 3) (n := 1)).symm b <;>
            simp [Matrix.fromBlocks]
        rw [h1 i j]
        cases (finSumFinEquiv (m := 3) (n := 1)).symm i <;>
          cases (finSumFinEquiv (m := 3) (n := 1)).symm j
        · exact hw3_K _ _
        · exact ⟨0, map_zero ι⟩
        · exact ⟨0, map_zero ι⟩
        · exact ⟨0, map_zero ι⟩
    have hc := DoubleAlg.diffK0_conj_unitary hι
      (diagSum (w3.1 * D3 * star w3.1) (0 : Mat 1 L)) (diagSum D3 (0 : Mat 1 L))
      (isStarProjection_diagSum (isStarProjection_conj_unitary hD3_proj w3) (IsStarProjection.zero (R := Mat 1 L)))
      (isStarProjection_diagSum hD3_proj (IsStarProjection.zero (R := Mat 1 L))) hdiag_K σ
    exact ((hcongr4 _ _ _ _ _ _ _ _ _ _ hR_σ hD_σ).trans hc).trans hdiag
  have hstep_A : DoubleAlg.diffK0 hι M3Q M3P hM3Q_proj hM3P_proj hM3_K =
      DoubleAlg.diffK0 hι (w3.1 * D3 * star w3.1) D3
        (isStarProjection_conj_unitary hD3_proj w3) hD3_proj hw3_K := by
    have hc := DoubleAlg.diffK0_conj_unitary hι (w3.1 * D3 * star w3.1) D3
      (isStarProjection_conj_unitary hD3_proj w3) hD3_proj hw3_K A_u
    exact (hcongr3 _ _ _ _ _ _ _ _ _ _ hconj_A.symm hA1.symm).trans hc
  have hstep_diag : DoubleAlg.diffK0 hι M3Q M3P hM3Q_proj hM3P_proj hM3_K =
      DoubleAlg.diffK0 hι (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) (Matrix.of fun (_ _ : Fin 1) => 1 - P₀)
        h1mQ_proj h1mP_proj h1PQ_K := by
    have hM3Q_eq : M3Q = diagSum (diagSum (1 : Mat 1 L) (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀)) (1 : Mat 1 L) :=
      Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [M3Q, diagSum, rectDiagSum, Matrix.reindex_apply, hs20, hs21, hs22, hs10, hs11,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂]
    have hM3P_eq : M3P = diagSum (diagSum (1 : Mat 1 L) (Matrix.of fun (_ _ : Fin 1) => 1 - P₀)) (1 : Mat 1 L) :=
      Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [M3P, diagSum, rectDiagSum, Matrix.reindex_apply, hs20, hs21, hs22, hs10, hs11,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂]
    have h1_K : ∀ i j : Fin 2,
        diagSum (1 : Mat 1 L) (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) i j -
        diagSum (1 : Mat 1 L) (Matrix.of fun (_ _ : Fin 1) => 1 - P₀) i j ∈ Set.range ι :=
      fun i j => by
        have h_eq : ∀ a b : Fin 2,
            diagSum (1 : Mat 1 L) (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) a b -
            diagSum (1 : Mat 1 L) (Matrix.of fun (_ _ : Fin 1) => 1 - P₀) a b =
              match (finSumFinEquiv (m := 1) (n := 1)).symm a, (finSumFinEquiv (m := 1) (n := 1)).symm b with
              | Sum.inr _, Sum.inr _ => (1 - Q₀) - (1 - P₀)
              | _, _ => 0 := fun a b => by
          change Matrix.fromBlocks (1 : Mat 1 L) 0 0 (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) _ _ -
              Matrix.fromBlocks (1 : Mat 1 L) 0 0 (Matrix.of fun (_ _ : Fin 1) => 1 - P₀) _ _ = _
          cases (finSumFinEquiv (m := 1) (n := 1)).symm a <;>
            cases (finSumFinEquiv (m := 1) (n := 1)).symm b <;>
            simp [Matrix.fromBlocks]
        rw [h_eq i j]
        cases (finSumFinEquiv (m := 1) (n := 1)).symm i <;>
          cases (finSumFinEquiv (m := 1) (n := 1)).symm j
        · exact ⟨0, map_zero ι⟩
        · exact ⟨0, map_zero ι⟩
        · exact ⟨0, map_zero ι⟩
        · exact h1PQ_K 0 0
    have h1 := DoubleAlg.diffK0_diagSum hι
      (diagSum (1 : Mat 1 L) (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀))
      (diagSum (1 : Mat 1 L) (Matrix.of fun (_ _ : Fin 1) => 1 - P₀))
      (isStarProjection_diagSum (IsStarProjection.one (R := Mat 1 L)) h1mQ_proj)
      (isStarProjection_diagSum (IsStarProjection.one (R := Mat 1 L)) h1mP_proj) h1_K
      (1 : Mat 1 L) (1 : Mat 1 L)
      (IsStarProjection.one (R := Mat 1 L)) (IsStarProjection.one (R := Mat 1 L))
      (fun _ _ => ⟨0, by simp⟩)
    have h2 := DoubleAlg.diffK0_diagSum hι
      (1 : Mat 1 L) (1 : Mat 1 L)
      (IsStarProjection.one (R := Mat 1 L)) (IsStarProjection.one (R := Mat 1 L))
      (fun _ _ => ⟨0, by simp⟩)
      (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) (Matrix.of fun (_ _ : Fin 1) => 1 - P₀) h1mQ_proj h1mP_proj h1PQ_K
    rw [DoubleAlg.diffK0_self, add_zero] at h1
    rw [DoubleAlg.diffK0_self, zero_add] at h2
    exact (hcongr3 _ _ _ _ _ _ _ _ _ _ hM3Q_eq hM3P_eq).trans (h1.trans h2)
  exact hstep_σ.trans (hstep_A.symm.trans hstep_diag)

private lemma indexMap_hB1 {L : Type*} [Ring L] [StarRing L]
    (β₀ β₁ P₀ Q₀ : L)
    (hβ0_iso' : star β₀ * β₀ = 1) (hβ0_rng' : β₀ * star β₀ = P₀)
    (hβ1_iso' : star β₁ * β₁ = 1) (hβ1_rng' : β₁ * star β₁ = Q₀)
    (hP0_proj : IsStarProjection P₀) (hQ0_proj : IsStarProjection Q₀)
    (h1mP_β0 : (1 - P₀) * β₀ = 0) (hβ0_1mP : star β₀ * (1 - P₀) = 0)
    (h1mQ_β1 : (1 - Q₀) * β₁ = 0) (hβ1_1mQ : star β₁ * (1 - Q₀) = 0)
    (B_u : unitary (Mat 3 L))
    (W₀M W₁M : Mat 2 L)
    (hW0_eq : W₀M = ![![β₀, 1 - P₀], ![0, star β₀]])
    (hW1_eq : W₁M = ![![star β₁, 0], ![1 - Q₀, β₁]])
    (hB_eq : B_u.1 = ![![(W₁M * W₀M) 0 0, (W₁M * W₀M) 0 1, 0],
      ![(W₁M * W₀M) 1 0, (W₁M * W₀M) 1 1, 0],
      ![0, 0, 1]]) :
    B_u.1 * (Matrix.of ![![1, 0, 0], ![0, 1 - P₀, 0], ![0, 0, 1]] : Mat 3 L) * star B_u.1 =
      (Matrix.of ![![1, 0, 0], ![0, 1 - Q₀, 0], ![0, 0, 1]] : Mat 3 L) := by
  let P3 : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 1 - P₀, 0], ![0, 0, 1]]
  let Q3 : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 1 - Q₀, 0], ![0, 0, 1]]
  have h1mP_sq : (1 - P₀) * (1 - P₀) = 1 - P₀ := hP0_proj.one_sub.isIdempotentElem.eq
  have h1mP_sa : star (1 - P₀) = 1 - P₀ := hP0_proj.one_sub.isSelfAdjoint.star_eq
  have h1mQ_sq : (1 - Q₀) * (1 - Q₀) = 1 - Q₀ := hQ0_proj.one_sub.isIdempotentElem.eq
  have h1mQ_sa : star (1 - Q₀) = 1 - Q₀ := hQ0_proj.one_sub.isSelfAdjoint.star_eq
  let W10 : Mat 2 L := W₁M * W₀M
  have hW10_00 : W10 0 0 = star β₁ * β₀ := by
    change (W₁M * W₀M) 0 0 = star β₁ * β₀
    rw [Matrix.mul_apply, Fin.sum_univ_two, hW1_eq, hW0_eq]; simp
  have hW10_01 : W10 0 1 = star β₁ * (1 - P₀) := by
    change (W₁M * W₀M) 0 1 = star β₁ * (1 - P₀)
    rw [Matrix.mul_apply, Fin.sum_univ_two, hW1_eq, hW0_eq]; simp
  have hW10_10 : W10 1 0 = (1 - Q₀) * β₀ := by
    change (W₁M * W₀M) 1 0 = (1 - Q₀) * β₀
    rw [Matrix.mul_apply, Fin.sum_univ_two, hW1_eq, hW0_eq]; simp
  have hW10_11 : W10 1 1 = (1 - Q₀) * (1 - P₀) + β₁ * star β₀ := by
    change (W₁M * W₀M) 1 1 = (1 - Q₀) * (1 - P₀) + β₁ * star β₀
    rw [Matrix.mul_apply, Fin.sum_univ_two, hW1_eq, hW0_eq]; simp
  let MP : Mat 2 L := ![![1, 0], ![0, 1 - P₀]]
  let MQ : Mat 2 L := ![![1, 0], ![0, 1 - Q₀]]
  have hW10_P : W10 * MP * star W10 = MQ := by
    have hPsum : P₀ + (1 - P₀) = 1 := add_sub_cancel P₀ 1
    have hW10_M : W10 * MP =
        ![![star β₁ * β₀, star β₁ * (1 - P₀)], ![(1 - Q₀) * β₀, (1 - Q₀) * (1 - P₀)]] := by
      refine Matrix.ext fun r c => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;>
        simp [MP, hW10_00, hW10_01, hW10_10, hW10_11, add_mul, mul_assoc, h1mP_sq, hβ0_1mP]
    refine Matrix.ext fun r c => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [hW10_M]
    have hst00 : star W10 0 0 = star β₀ * β₁ := by
      simp [Matrix.conjTranspose_apply, hW10_00]
    have hst01 : star W10 0 1 = star β₀ * (1 - Q₀) := by
      simp [Matrix.conjTranspose_apply, hW10_10, h1mQ_sa]
    have hst10 : star W10 1 0 = (1 - P₀) * β₁ := by
      simp [Matrix.conjTranspose_apply, hW10_01, h1mP_sa]
    have hst11 : star W10 1 1 = (1 - P₀) * (1 - Q₀) + β₀ * star β₁ := by
      simp [Matrix.conjTranspose_apply, hW10_11, h1mP_sa, h1mQ_sa]
    fin_cases r <;> fin_cases c
    · change star β₁ * β₀ * star W10 0 0 + star β₁ * (1 - P₀) * star W10 1 0 = 1
      rw [hst00, hst10]
      calc star β₁ * β₀ * (star β₀ * β₁) + star β₁ * (1 - P₀) * ((1 - P₀) * β₁)
          = star β₁ * ((β₀ * star β₀) * β₁) + star β₁ * (((1 - P₀) * (1 - P₀)) * β₁) := by
              simp only [mul_assoc]
        _ = star β₁ * ((P₀ + (1 - P₀)) * β₁) := by
              rw [hβ0_rng', h1mP_sq, ← mul_add, ← add_mul]
        _ = 1 := by rw [hPsum, one_mul, hβ1_iso']
    · change star β₁ * β₀ * star W10 0 1 + star β₁ * (1 - P₀) * star W10 1 1 = 0
      rw [hst01, hst11]
      calc star β₁ * β₀ * (star β₀ * (1 - Q₀)) +
            star β₁ * (1 - P₀) * ((1 - P₀) * (1 - Q₀) + β₀ * star β₁)
          = star β₁ * ((β₀ * star β₀) * (1 - Q₀)) +
            (star β₁ * (((1 - P₀) * (1 - P₀)) * (1 - Q₀)) +
             star β₁ * (((1 - P₀) * β₀) * star β₁)) := by
              rw [mul_add]; simp only [mul_assoc]
        _ = star β₁ * ((P₀ + (1 - P₀)) * (1 - Q₀)) := by
              rw [hβ0_rng', h1mP_sq, h1mP_β0, zero_mul, mul_zero, add_zero, ← mul_add, ← add_mul]
        _ = 0 := by rw [hPsum, one_mul, hβ1_1mQ]
    · change (1 - Q₀) * β₀ * star W10 0 0 + (1 - Q₀) * (1 - P₀) * star W10 1 0 = 0
      rw [hst00, hst10]
      calc (1 - Q₀) * β₀ * (star β₀ * β₁) + (1 - Q₀) * (1 - P₀) * ((1 - P₀) * β₁)
          = (1 - Q₀) * ((β₀ * star β₀) * β₁) + (1 - Q₀) * (((1 - P₀) * (1 - P₀)) * β₁) := by
              simp only [mul_assoc]
        _ = (1 - Q₀) * ((P₀ + (1 - P₀)) * β₁) := by
              rw [hβ0_rng', h1mP_sq, ← mul_add, ← add_mul]
        _ = 0 := by rw [hPsum, one_mul, h1mQ_β1]
    · change (1 - Q₀) * β₀ * star W10 0 1 + (1 - Q₀) * (1 - P₀) * star W10 1 1 = 1 - Q₀
      rw [hst01, hst11]
      calc (1 - Q₀) * β₀ * (star β₀ * (1 - Q₀)) +
            (1 - Q₀) * (1 - P₀) * ((1 - P₀) * (1 - Q₀) + β₀ * star β₁)
          = (1 - Q₀) * ((β₀ * star β₀) * (1 - Q₀)) +
            ((1 - Q₀) * (((1 - P₀) * (1 - P₀)) * (1 - Q₀)) +
             (1 - Q₀) * (((1 - P₀) * β₀) * star β₁)) := by
              rw [mul_add]; simp only [mul_assoc]
        _ = (1 - Q₀) * ((P₀ + (1 - P₀)) * (1 - Q₀)) := by
              rw [hβ0_rng', h1mP_sq, h1mP_β0, zero_mul, mul_zero, add_zero, ← mul_add, ← add_mul]
        _ = 1 - Q₀ := by rw [hPsum, one_mul, h1mQ_sq]
  have hBP : B_u.1 * P3 =
      (Matrix.of ![![(W10 * MP) 0 0, (W10 * MP) 0 1, 0],
        ![(W10 * MP) 1 0, (W10 * MP) 1 1, 0],
        ![0, 0, 1]] : Mat 3 L) := by
    refine Matrix.ext fun r c => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three, hB_eq]
    fin_cases r <;> fin_cases c <;>
      (simp only [P3, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
         mul_zero, zero_mul, add_zero, zero_add, mul_one];
       try (rw [Matrix.mul_apply (M := W10) (N := MP), Fin.sum_univ_two]; simp only [W10, MP, Fin.zero_eta, Fin.mk_one,
         Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
         mul_zero, zero_mul, add_zero, zero_add, mul_one]);
       try rfl)
  have hBs : star B_u.1 =
      (Matrix.of ![![star (W10 0 0), star (W10 1 0), 0],
        ![star (W10 0 1), star (W10 1 1), 0],
        ![0, 0, 1]] : Mat 3 L) := Matrix.ext fun r c => by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hB_eq]
    fin_cases r <;> fin_cases c <;>
      simp only [W10, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        star_one, star_zero]
  have h00 := congrFun (congrFun hW10_P 0) 0
  have h01 := congrFun (congrFun hW10_P 0) 1
  have h10 := congrFun (congrFun hW10_P 1) 0
  have h11 := congrFun (congrFun hW10_P 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at h00 h01 h10 h11
  change (B_u.1 * P3) * star B_u.1 = Q3
  rw [hBP, hBs]
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;>
    simp only [Q3, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] <;>
    first | exact h00 | exact h01 | exact h10 | exact h11 | rfl

private lemma indexMap_hRD_K {B : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S' : Adjointable B (StdHilbert B) (StdHilbert B))
    (w4 : unitary (Mat 4 (Adjointable B (StdHilbert B) (StdHilbert B))))
    (uQ : unitary (Calkin B (StdHilbert B)))
    (huQ_val : uQ.1 = calkinMk B (StdHilbert B) S')
    (hπ_w4 : mapMat 4 (calkinMk B (StdHilbert B)) w4.1 =
      ![![calkinMk B (StdHilbert B) S', 0, 0, 0], ![0, 1, 0, 0],
        ![0, 0, star (calkinMk B (StdHilbert B) S'), 0], ![0, 0, 0, 1]])
    (D : Mat 4 ℂ)
    (hD_eq : D = ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
    (D_L : Mat 4 (Adjointable B (StdHilbert B) (StdHilbert B)))
    (hD_L : D_L = fun i j => algebraMap ℂ _ (D i j))
    (R : Mat 4 (Adjointable B (StdHilbert B) (StdHilbert B)))
    (hR_eq : R = w4.1 * D_L * star w4.1) :
    ∀ i j : Fin 4, R i j - D_L i j ∈ Set.range (compactIncl B (StdHilbert B)) := fun i j => by
  let Q := Calkin B (StdHilbert B)
  let π := calkinMk B (StdHilbert B)
  apply ((exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)) _).mp
  rw [map_sub]
  let D_Q : Mat 4 Q := fun x y => algebraMap ℂ Q (D x y)
  let W4Q : Mat 4 Q := ![![π S', 0, 0, 0], ![0, 1, 0, 0], ![0, 0, star (π S'), 0], ![0, 0, 0, 1]]
  let WDQ : Mat 4 Q := ![![π S', 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  have hπD : mapMat 4 π D_L = D_Q := by
    rw [hD_L]; exact Matrix.ext fun a b => AlgHomClass.commutes π (D a b)
  have hπR : mapMat 4 π R = mapMat 4 π D_L := by
    rw [hR_eq, map_mul, map_mul, map_star, hπ_w4, hπD]
    change W4Q * D_Q * star W4Q = D_Q
    have hS1 : π S' * star (π S') = 1 := by rw [← huQ_val]; exact (Unitary.mem_iff.mp uQ.2).2
    have hWD : W4Q * D_Q = WDQ := by
      refine Matrix.ext fun a r => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases a <;> fin_cases r <;> simp [W4Q, D_Q, WDQ, hD_eq, map_one, map_zero]
    rw [hWD]
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    fin_cases a <;> fin_cases b <;> simp [W4Q, D_Q, WDQ, hD_eq, hS1, map_one, map_zero, star_one] <;>
      exact star_zero Q
  exact sub_eq_zero.mpr (congrFun (congrFun hπR i) j)

private lemma indexMap_hconj_A {L : Type*} [Ring L] [StarRing L]
    (A_u B_u : unitary (Mat 3 L)) (D3 P3 Q3 : Mat 3 L)
    (hA1 : A_u.1 * D3 * star A_u.1 = P3)
    (hB1 : B_u.1 * P3 * star B_u.1 = Q3) :
    A_u.1 * ((A_u⁻¹ * B_u * A_u).1 * D3 * star (A_u⁻¹ * B_u * A_u).1) * star A_u.1 = Q3 := by
  let w3 : unitary (Mat 3 L) := A_u⁻¹ * B_u * A_u
  have hAw : A_u.1 * w3.1 = B_u.1 * A_u.1 := by
    change A_u.1 * ((A_u⁻¹).1 * B_u.1 * A_u.1) = B_u.1 * A_u.1
    rw [show (A_u⁻¹).1 = star A_u.1 from rfl, ← mul_assoc, ← mul_assoc,
      (Unitary.mem_iff.mp A_u.2).2, one_mul]
  calc A_u.1 * (w3.1 * D3 * star w3.1) * star A_u.1
      = (A_u.1 * w3.1) * D3 * star (A_u.1 * w3.1) := by
        rw [star_mul]; simp only [mul_assoc]
    _ = B_u.1 * (A_u.1 * D3 * star A_u.1) * star B_u.1 := by
        rw [hAw, star_mul]; simp only [mul_assoc]
    _ = Q3 := by rw [hA1, hB1]

private lemma indexMap_partialIsom_tail
    (S' P₀ Q₀ : Adjointable B (StdHilbert B) (StdHilbert B))
    (hP0_proj : IsStarProjection P₀) (hQ0_proj : IsStarProjection Q₀)
    (hPQ_K : P₀ - Q₀ ∈ compactClosedStarIdeal B (StdHilbert B))
    (hL' : S'.adj.comp S' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (hR' : S'.comp S'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B))
    (A_u w3 : unitary (Mat 3 (Adjointable B (StdHilbert B) (StdHilbert B))))
    (σ w4 : unitary (Mat 4 (Adjointable B (StdHilbert B) (StdHilbert B))))
    (hσ_eq : σ.1 = fun i j : Fin 4 => if i = Equiv.swap 1 2 j then (1 : Adjointable B (StdHilbert B) (StdHilbert B)) else 0)
    (hw4_eq : w4.1 = σ.1 * (unitaryDiagSum w3 (1 : unitary (Mat 1 (Adjointable B (StdHilbert B) (StdHilbert B))))).1 * star σ.1)
    (hπ_w3 : mapMat 3 (calkinMk B (StdHilbert B)) w3.1 =
      ![![calkinMk B (StdHilbert B) S', 0, 0], ![0, star (calkinMk B (StdHilbert B) S'), 0], ![0, 0, 1]])
    (hA1 : A_u.1 * (Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] : Mat 3 (Adjointable B (StdHilbert B) (StdHilbert B))) * star A_u.1 =
      (Matrix.of ![![1, 0, 0], ![0, 1 - P₀, 0], ![0, 0, 1]] : Mat 3 (Adjointable B (StdHilbert B) (StdHilbert B))))
    (hconj_A : A_u.1 * (w3.1 * (Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] : Mat 3 (Adjointable B (StdHilbert B) (StdHilbert B))) * star w3.1) * star A_u.1 =
      (Matrix.of ![![1, 0, 0], ![0, 1 - Q₀, 0], ![0, 0, 1]] : Mat 3 (Adjointable B (StdHilbert B) (StdHilbert B)))) :
    K1.indexMap
      (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B))
      (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S' hL' hR')))) =
    DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
      (Matrix.of fun (_ _ : Fin 1) => 1 - Q₀) (Matrix.of fun (_ _ : Fin 1) => 1 - P₀)
      (isStarProjection_mat1 hQ0_proj.one_sub) (isStarProjection_mat1 hP0_proj.one_sub)
      (fun _ _ => ⟨⟨P₀ - Q₀, hPQ_K⟩, by change P₀ - Q₀ = (1 - Q₀) - (1 - P₀); abel⟩) := by
  let L := Adjointable B (StdHilbert B) (StdHilbert B)
  let K := CompactOps B (StdHilbert B)
  let Q := Calkin B (StdHilbert B)
  let π := calkinMk B (StdHilbert B)
  let eL := K0.unitizationSplitEquiv L
  let eQ := K0.unitizationSplitEquiv Q
  let uQ : unitary Q := calkinUnitaryOfFredholm S' hL' hR'
  let u_lift : unitary (Mat 1 (Unitization ℂ Q)) :=
    ⟨Matrix.of fun _ _ => eQ.symm (1, uQ.1), by
      constructor <;> refine Matrix.ext fun i j => ?_
      · rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← map_star, ← map_mul]
        have h1 : star ((1 : ℂ), uQ.1) * (1, uQ.1) = (1 : ℂ × Q) :=
          Prod.ext (by simp) (Unitary.mem_iff.mp uQ.2).1
        rw [h1, map_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
      · rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← map_star, ← map_mul]
        have h1 : ((1 : ℂ), uQ.1) * star ((1 : ℂ), uQ.1) = (1 : ℂ × Q) :=
          Prod.ext (by simp) (Unitary.mem_iff.mp uQ.2).2
        rw [h1, map_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]⟩
  have hu_eq_symm : (K1.equivK1Unital Q).symm (K1Unital.classOf (mat1Unitary uQ)) =
      K1Unital.classOf u_lift :=
    k1_symm_classOf_eq_lift Q uQ
  let u2 : unitary (Mat 2 (Unitization ℂ Q)) :=
    unitaryDiagSum u_lift (1 : unitary (Mat 1 (Unitization ℂ Q)))
  have hu2_cls : K1Unital.classOf u2 = K1Unital.classOf u_lift :=
    K1Unital.classOf_diagSum_one_right u_lift
  let w_tilde : unitary (Mat 4 (Unitization ℂ L)) := liftSplitUnitaryMat L eL w4
  have hπ_w4 : mapMat 4 π w4.1 =
      ![![π S', 0, 0, 0], ![0, 1, 0, 0], ![0, 0, star (π S'), 0], ![0, 0, 0, 1]] := by
    have hσ' : σ = ⟨fun i j => if i = Equiv.swap 1 2 j then 1 else 0, isUnitary_swap12 L⟩ :=
      Subtype.ext hσ_eq
    have hw4' : w4 = σ * unitaryDiagSum w3 (1 : unitary (Mat 1 L)) * star σ :=
      Subtype.ext hw4_eq
    rw [hw4', hσ']; exact mapMat4_conj_swap12 π w3 (π S') hπ_w3
  have hw_tilde_map : unitaryMapMat (Unitization.starMap π.toNonUnitalStarAlgHom) w_tilde =
      unitaryDiagSum u2 (star u2) :=
    unitaryMapMat_liftSplit_eq π w4 uQ hπ_w4
  let D : Mat 4 ℂ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let D_L : Mat 4 L := fun i j => algebraMap ℂ L (D i j)
  let R : Mat 4 L := w4.1 * D_L * star w4.1
  have hD_proj : IsStarProjection D_L :=
    ⟨Matrix.ext fun i j => by
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        simp only [D_L, ← map_mul, ← map_add]
        congr 1
        fin_cases i <;> fin_cases j <;> simp [D],
     Matrix.ext fun i j => by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        fin_cases i <;> fin_cases j <;> simp [D_L, D, map_one, map_zero, star_one] <;> exact star_zero L⟩
  have hR_proj : IsStarProjection R := isStarProjection_conj_unitary hD_proj w4
  have hRD_K : ∀ i j : Fin 4, R i j - D_L i j ∈ Set.range (compactIncl B (StdHilbert B)) :=
    indexMap_hRD_K S' w4 uQ rfl hπ_w4 D rfl D_L rfl R rfl
  let K_ent : Fin 4 → Fin 4 → K := fun i j => (hRD_K i j).choose
  have hK_ent : ∀ i j : Fin 4, compactIncl B (StdHilbert B) (K_ent i j) = R i j - D_L i j :=
    fun i j => (hRD_K i j).choose_spec
  let p0 : Mat 4 (Unitization ℂ K) := fun i j => Unitization.inl (D i j) + Unitization.inr (K_ent i j)
  have hp0_map : mapMat 4 (Unitization.starMap (compactIncl B (StdHilbert B))) p0 =
      w_tilde.1 * diagSum (1 : Mat 2 (Unitization ℂ L)) (0 : Mat 2 (Unitization ℂ L)) * star w_tilde.1 :=
    indexMap_hp0_map (compactIncl B (StdHilbert B)) w4 D rfl K_ent hK_ent
  have hp0_proj : IsStarProjection p0 := by
    have hinj : Function.Injective (mapMat 4 (Unitization.starMap (compactIncl B (StdHilbert B)))) :=
      mapMat_injective 4 (Unitization.starMap_injective compactIncl_injective)
    have htr := isStarProjection_conj_unitary
      (isStarProjection_diagSum (IsStarProjection.one (R := Mat 2 (Unitization ℂ L)))
        (IsStarProjection.zero (R := Mat 2 (Unitization ℂ L)))) w_tilde
    exact ⟨hinj (by rw [map_mul, hp0_map]; exact htr.isIdempotentElem.eq),
           hinj (by rw [map_star, hp0_map]; exact htr.isSelfAdjoint.star_eq)⟩
  have hidx_eq := K1.indexMap_eq_of_lift (φ := compactIncl B (StdHilbert B))
    (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
    compactIncl_injective calkinMk_surjective exact_compactIncl_calkinMk
    u2 w_tilde hw_tilde_map p0 hp0_proj hp0_map
  have hL_diff_lift := indexMap_hL_diff_lift
    (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
    D R D_L rfl hR_proj hD_proj hRD_K K_ent hK_ent p0 rfl hp0_proj
  have hfin := indexMap_hsteps
    (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
    P₀ Q₀ hP0_proj hQ0_proj ⟨⟨P₀ - Q₀, hPQ_K⟩, rfl⟩ A_u w3 σ hσ_eq D rfl D_L R rfl w4 hw4_eq rfl hR_proj hD_proj hRD_K
    hA1 hconj_A
  rw [hu_eq_symm, ← hu2_cls, hidx_eq, hL_diff_lift]
  exact hfin

private lemma indexMap_partialIsom_eq_diffK0
    (β₀ β₁ P₀ Q₀ : Adjointable B (StdHilbert B) (StdHilbert B))
    (hβ0_iso : β₀.adj.comp β₀ = Adjointable.id B (StdHilbert B))
    (hβ0_rng : β₀.comp β₀.adj = P₀)
    (hβ1_iso : β₁.adj.comp β₁ = Adjointable.id B (StdHilbert B))
    (hβ1_rng : β₁.comp β₁.adj = Q₀)
    (hP0_proj : IsStarProjection P₀) (hQ0_proj : IsStarProjection Q₀)
    (hPQ_K : P₀ - Q₀ ∈ compactClosedStarIdeal B (StdHilbert B))
    (hL' : (β₁.adj.comp β₀).adj.comp (β₁.adj.comp β₀) - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B))
    (hR' : (β₁.adj.comp β₀).comp (β₁.adj.comp β₀).adj - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B)) :
    K1.indexMap
      (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B))
      (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
      ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm (β₁.adj.comp β₀) hL' hR')))) =
    DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
      (fun (_ _ : Fin 1) => P₀ : Mat 1 (Adjointable B (StdHilbert B) (StdHilbert B)))
      (fun (_ _ : Fin 1) => Q₀ : Mat 1 (Adjointable B (StdHilbert B) (StdHilbert B)))
      (isStarProjection_mat1 hP0_proj)
      (isStarProjection_mat1 hQ0_proj)
      (fun _ _ => ⟨⟨P₀ - Q₀, hPQ_K⟩, rfl⟩) := by
  let S' := β₁.adj.comp β₀
  -- Explicit 3×3 unitary `w₃ = diag(1, W₀*) * diag(W₁ * W₀, 1) * diag(1, W₀)`
  let L := Adjointable B (StdHilbert B) (StdHilbert B)
  let K := CompactOps B (StdHilbert B)
  let Q := Calkin B (StdHilbert B)
  let π := calkinMk B (StdHilbert B)
  have hβ0_iso' : star β₀ * β₀ = 1 := hβ0_iso
  have hβ0_rng' : β₀ * star β₀ = P₀ := hβ0_rng
  have hβ1_iso' : star β₁ * β₁ = 1 := hβ1_iso
  have hβ1_rng' : β₁ * star β₁ = Q₀ := hβ1_rng
  have hS'_eq : S' = star β₁ * β₀ := rfl
  have h1mP_β0 : (1 - P₀) * β₀ = 0 := by
    rw [sub_mul, one_mul, ← hβ0_rng', mul_assoc, hβ0_iso', mul_one, sub_self]
  have hβ0_1mP : star β₀ * (1 - P₀) = 0 := by
    have := congrArg star h1mP_β0
    rwa [star_mul, star_sub, star_one, hP0_proj.isSelfAdjoint.star_eq, star_zero] at this
  have h1mQ_β1 : (1 - Q₀) * β₁ = 0 := by
    rw [sub_mul, one_mul, ← hβ1_rng', mul_assoc, hβ1_iso', mul_one, sub_self]
  have hβ1_1mQ : star β₁ * (1 - Q₀) = 0 := by
    have := congrArg star h1mQ_β1
    rwa [star_mul, star_sub, star_one, hQ0_proj.isSelfAdjoint.star_eq, star_zero] at this
  let W₀M : Mat 2 L := ![![β₀, 1 - P₀], ![0, star β₀]]
  let W₁M : Mat 2 L := ![![star β₁, 0], ![1 - Q₀, β₁]]
  have hW0_u : W₀M ∈ unitary (Mat 2 L) :=
    isUnitary_partialIsom_right β₀ P₀ hβ0_iso' hβ0_rng' hP0_proj
  have hW1_u : W₁M ∈ unitary (Mat 2 L) :=
    isUnitary_partialIsom_left β₁ Q₀ hβ1_iso' hβ1_rng' hQ0_proj
  let A_mat : Mat 3 L := ![![1, 0, 0], ![0, W₀M 0 0, W₀M 0 1], ![0, W₀M 1 0, W₀M 1 1]]
  let B_mat : Mat 3 L := ![![(W₁M * W₀M) 0 0, (W₁M * W₀M) 0 1, 0], ![(W₁M * W₀M) 1 0, (W₁M * W₀M) 1 1, 0], ![0, 0, 1]]
  let A_u : unitary (Mat 3 L) := ⟨A_mat, isUnitary_block3_bot ⟨W₀M, hW0_u⟩⟩
  let B_u : unitary (Mat 3 L) := ⟨B_mat, isUnitary_block3_top ⟨W₁M * W₀M, mul_mem hW1_u hW0_u⟩⟩
  let w3 : unitary (Mat 3 L) := A_u⁻¹ * B_u * A_u
  let σ : unitary (Mat 4 L) := ⟨fun i j => if i = Equiv.swap 1 2 j then 1 else 0, isUnitary_swap12 L⟩
  let w4 : unitary (Mat 4 L) := σ * unitaryDiagSum w3 (1 : unitary (Mat 1 L)) * star σ
  have hπ_PQ : π P₀ = π Q₀ := by
    rw [← sub_eq_zero, ← map_sub]
    exact ((exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)) _).mpr ⟨⟨P₀ - Q₀, hPQ_K⟩, rfl⟩
  have hπ_w3 : mapMat 3 π w3.1 = ![![π S', 0, 0], ![0, star (π S'), 0], ![0, 0, 1]] :=
    indexMap_hπ_w3 π β₀ β₁ P₀ Q₀ hβ0_iso' hβ0_rng' hβ1_iso' hβ1_rng' hP0_proj hπ_PQ
      h1mP_β0 hβ0_1mP h1mQ_β1 hβ1_1mQ A_u B_u rfl rfl
  let P3 : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 1 - P₀, 0], ![0, 0, 1]]
  let D3 : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  let Q3 : Mat 3 L := Matrix.of ![![1, 0, 0], ![0, 1 - Q₀, 0], ![0, 0, 1]]
  have hA1 : A_u.1 * D3 * star A_u.1 = P3 :=
    indexMap_hA1 β₀ P₀ hβ0_iso' hP0_proj h1mP_β0 hβ0_1mP A_u rfl
  have hB1 : B_u.1 * P3 * star B_u.1 = Q3 :=
    indexMap_hB1 β₀ β₁ P₀ Q₀ hβ0_iso' hβ0_rng' hβ1_iso' hβ1_rng' hP0_proj hQ0_proj
      h1mP_β0 hβ0_1mP h1mQ_β1 hβ1_1mQ B_u W₀M W₁M rfl rfl rfl
  have hconj_A : A_u.1 * (w3.1 * D3 * star w3.1) * star A_u.1 = Q3 :=
    indexMap_hconj_A A_u B_u D3 P3 Q3 hA1 hB1
  have hmid := diffK0_one_sub_swap P₀ Q₀ hP0_proj hQ0_proj hPQ_K
  exact (indexMap_partialIsom_tail S' P₀ Q₀ hP0_proj hQ0_proj hPQ_K hL' hR'
    A_u w3 σ w4 rfl rfl hπ_w3 hA1 hconj_A).trans hmid

private lemma fredholmPair_even_odd {n : ℕ} (p : Mat n (Unitization ℂ B)) (hp : IsStarProjection p) :
    evenProj (fredholmPair p hp) = diagOp (unitizationMatAction n p) 0 ∧
    oddProj (fredholmPair p hp) = diagOp 0 (unitizationMatAction n (mapMat n (unitizationScalarHom B) p)) := by
  let P := unitizationMatAction n p
  let Q := unitizationMatAction n (mapMat n (unitizationScalarHom B) p)
  have hg_fst : ∀ x, (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)
      ((diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))).toFun x)).1 =
      (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) x).1 := fun x =>
    diagOp_fst_toFun _ _ x
  have hg_snd : ∀ x, (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)
      ((diagOp (Adjointable.id B (StdFinite n B)) (-Adjointable.id B (StdFinite n B))).toFun x)).2 =
      -(WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) x).2 := fun x =>
    diagOp_snd_toFun _ _ x
  constructor
  · exact Adjointable.ext fun x => by
      let y := WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) x
      refine (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext ?_ ?_)
      · change (2 : ℂ)⁻¹ • ((WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) ((1 : ℂ) • diagOp P Q x)).1 +
            (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)
              ((1 : ℂ) • diagOp P Q ((diagOp (Adjointable.id _ _) (-Adjointable.id _ _)).toFun x))).1) =
          (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (diagOp P 0 x)).1
        rw [one_smul, one_smul, diagOp_fst_toFun P Q x, diagOp_fst_toFun P Q _, diagOp_fst_toFun P 0 x, hg_fst x]
        change (2 : ℂ)⁻¹ • (P y.1 + P y.1) = P y.1
        rw [← two_smul ℂ, smul_smul]; norm_num
      · change (2 : ℂ)⁻¹ • ((WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) ((1 : ℂ) • diagOp P Q x)).2 +
            (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)
              ((1 : ℂ) • diagOp P Q ((diagOp (Adjointable.id _ _) (-Adjointable.id _ _)).toFun x))).2) =
          (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (diagOp P 0 x)).2
        rw [one_smul, one_smul, diagOp_snd_toFun P Q x, diagOp_snd_toFun P Q _, diagOp_snd_toFun P 0 x, hg_snd x, Adjointable.zero_apply, Q.map_neg]
        change (2 : ℂ)⁻¹ • (Q y.2 + -Q y.2) = 0
        rw [add_neg_cancel, smul_zero]
  · exact Adjointable.ext fun x => by
      let y := WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) x
      refine (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext ?_ ?_)
      · change (2 : ℂ)⁻¹ • ((WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) ((1 : ℂ) • diagOp P Q x)).1 -
            (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)
              ((1 : ℂ) • diagOp P Q ((diagOp (Adjointable.id _ _) (-Adjointable.id _ _)).toFun x))).1) =
          (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (diagOp 0 Q x)).1
        rw [one_smul, one_smul, diagOp_fst_toFun P Q x, diagOp_fst_toFun P Q _, diagOp_fst_toFun 0 Q x, hg_fst x, Adjointable.zero_apply]
        change (2 : ℂ)⁻¹ • (P y.1 - P y.1) = 0
        rw [sub_self, smul_zero]
      · change (2 : ℂ)⁻¹ • ((WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) ((1 : ℂ) • diagOp P Q x)).2 -
            (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)
              ((1 : ℂ) • diagOp P Q ((diagOp (Adjointable.id _ _) (-Adjointable.id _ _)).toFun x))).2) =
          (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) (diagOp 0 Q x)).2
        rw [one_smul, one_smul, diagOp_snd_toFun P Q x, diagOp_snd_toFun P Q _, diagOp_snd_toFun 0 Q x, hg_snd x, Q.map_neg]
        change (2 : ℂ)⁻¹ • (Q y.2 - -Q y.2) = Q y.2
        rw [sub_neg_eq_add, ← two_smul ℂ, smul_smul]; norm_num

/-- Left inverse: `KK.toK0 (K0.toKK x) = x` for all `x ∈ K₀(B)`. -/
theorem KK.toK0_comp_toKK (x : K0 B) : KK.toK0 (K0.toKK x) = x := by
  obtain ⟨n, p, hp, rfl⟩ := K0.exists_eq_classOfSubScalar x
  by_cases hn : n = 0
  · subst hn
    have h0 : K0.classOfSubScalar p hp = 0 := by
      apply Subtype.ext
      change K0Unital.classOf p hp - K0Unital.classOf (mapMat 0 (unitizationScalarHom B) p) _ = 0
      exact sub_eq_zero.mpr (k0ClassOf_congr (Matrix.ext fun i => i.elim0))
    rw [h0, map_zero, map_zero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  rw [K0.toKK_classOfSubScalar]
  let sB := unitizationScalarHom B
  let q := mapMat n sB p
  have hq : IsStarProjection q := IsStarProjection.map hp (mapMat n sB)
  let P := unitizationMatAction n p
  let Q := unitizationMatAction n q
  have hP : IsStarProjection P := IsStarProjection.map hp (unitizationMatAction n)
  have hQ : IsStarProjection Q := IsStarProjection.map hq (unitizationMatAction n)
  let E := fredholmPair p hp
  obtain ⟨hEp, hEo⟩ := fredholmPair_even_odd p hp
  let j₀ : Adjointable B (evenMod E) (StdFinite n B) :=
    { toFun := fun v => (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1
      adjointFun := fun w => ⟨(WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).symm (P w, 0), by
        rw [hEp]
        exact (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
          (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                add_zero, zero_add, Equiv.apply_symm_apply]
              exact congrArg (fun T => T w) hP.isIdempotentElem.eq)
          (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                add_zero, zero_add, Equiv.apply_symm_apply]))⟩
      inner_map_left := fun v w => by
        have hv1 : P (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1 =
            (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1 := by
          have hv0 : diagOp P 0 v.1 = v.1 := (congrArg (fun T => T v.1) hEp).symm.trans v.2
          have h := congrArg (fun u => (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) u).1) hv0
          simp only [diagOp, blockOp, Adjointable.zero_apply,
            add_zero, zero_add, Equiv.apply_symm_apply] at h
          exact h
        change innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1 w =
          innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1 (P w) +
          innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2 0
        rw [innerR_zero_right, add_zero]
        have hPsa : P.adj = P := hP.isSelfAdjoint.star_eq
        calc innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1 w
            = innerR B (P (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1) w := by rw [hv1]
          _ = innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1 (P.adj w) := P.inner_map_left _ w
          _ = innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1 (P w) := by rw [hPsa] }
  let j₁ : Adjointable B (oddMod E) (StdFinite n B) :=
    { toFun := fun v => (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2
      adjointFun := fun w => ⟨(WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).symm (0, Q w), by
        rw [hEo]
        exact (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
          (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                add_zero, zero_add, Equiv.apply_symm_apply])
          (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
                add_zero, zero_add, Equiv.apply_symm_apply]
              exact congrArg (fun T => T w) hQ.isIdempotentElem.eq))⟩
      inner_map_left := fun v w => by
        have hv2 : Q (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2 =
            (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2 := by
          have hv0 : diagOp 0 Q v.1 = v.1 := (congrArg (fun T => T v.1) hEo).symm.trans v.2
          have h := congrArg (fun u => (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) u).2) hv0
          simp only [diagOp, blockOp, Adjointable.zero_apply,
            add_zero, zero_add, Equiv.apply_symm_apply] at h
          exact h
        change innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2 w =
          innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1 0 +
          innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2 (Q w)
        rw [innerR_zero_right, zero_add]
        have hQsa : Q.adj = Q := hQ.isSelfAdjoint.star_eq
        calc innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2 w
            = innerR B (Q (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2) w := by rw [hv2]
          _ = innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2 (Q.adj w) := Q.inner_map_left _ w
          _ = innerR B (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).2 (Q w) := by rw [hQsa] }
  have hj0_iso : j₀.adj.comp j₀ = Adjointable.id B (evenMod E) := Adjointable.ext fun v =>
    RangeProj.ext (by
      have hv : diagOp P 0 v.1 = v.1 := (congrArg (fun T => T v.1) hEp).symm.trans v.2
      refine (Eq.trans ?_ hv)
      exact (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
        (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
              add_zero, zero_add, Equiv.apply_symm_apply]; rfl)
        (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
              add_zero, zero_add, Equiv.apply_symm_apply]; rfl)))
  have hj0_rng : j₀.comp j₀.adj = P := Adjointable.ext fun _ => rfl
  have hj1_iso : j₁.adj.comp j₁ = Adjointable.id B (oddMod E) := Adjointable.ext fun v =>
    RangeProj.ext (by
      have hv : diagOp 0 Q v.1 = v.1 := (congrArg (fun T => T v.1) hEo).symm.trans v.2
      refine (Eq.trans ?_ hv)
      exact (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
        (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
              add_zero, zero_add, Equiv.apply_symm_apply]; rfl)
        (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
              add_zero, zero_add, Equiv.apply_symm_apply]; rfl)))
  have hj1_rng : j₁.comp j₁.adj = Q := Adjointable.ext fun _ => rfl
  have hS_eq : fredholmOp E = j₁.adj.comp j₀ := Adjointable.ext fun v =>
    RangeProj.ext (by
      have hsym : symmOp E = swapOp (B := B) (E := StdFinite n B) := Adjointable.ext fun z => by
        change (2 : ℂ)⁻¹ • (swapOp (B := B) (E := StdFinite n B) z +
          (swapOp (B := B) (E := StdFinite n B)).adj z) = swapOp (B := B) (E := StdFinite n B) z
        rw [swapOp_adj, ← two_smul ℂ, smul_smul]; norm_num
      change (oddProj E).toFun ((symmOp E).toFun v.1) =
        (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).symm
          (0, Q (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B) v.1).1)
      rw [hEo, hsym]
      exact (WithCStarModule.equiv Bᵐᵒᵖ (StdFinite n B × StdFinite n B)).injective (Prod.ext
        (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
              add_zero, zero_add, Equiv.apply_symm_apply])
        (by simp only [diagOp, blockOp, Adjointable.add_apply, Adjointable.zero_apply,
              add_zero, zero_add, Equiv.apply_symm_apply]; rfl)))
  let U₀ := (kasparov_stabilization (RangeProj.countablyGenerated (q := evenProj E) (hq := evenProj_isStarProjection E) E.countablyGenerated))
  let U₁ := (kasparov_stabilization (RangeProj.countablyGenerated (q := oddProj E) (hq := oddProj_isStarProjection E) E.countablyGenerated))
  let Ψ := stdFiniteAddHilbertEquiv (B := B) n
  let β₀ : Adjointable B (StdHilbert B) (StdHilbert B) :=
    Ψ.toAdjointable.comp ((diagOp j₀ (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable)
  let β₁ : Adjointable B (StdHilbert B) (StdHilbert B) :=
    Ψ.toAdjointable.comp ((diagOp j₁ (Adjointable.id B (StdHilbert B))).comp U₁.symm.toAdjointable)
  let P₀ : Adjointable B (StdHilbert B) (StdHilbert B) :=
    Ψ.toAdjointable.comp ((diagOp P (Adjointable.id B (StdHilbert B))).comp Ψ.symm.toAdjointable)
  let Q₀ : Adjointable B (StdHilbert B) (StdHilbert B) :=
    Ψ.toAdjointable.comp ((diagOp Q (Adjointable.id B (StdHilbert B))).comp Ψ.symm.toAdjointable)
  have h11 : Adjointable.comp (1 : Adjointable B (StdHilbert B) (StdHilbert B)) 1 =
      Adjointable.id B (StdHilbert B) := Adjointable.ext fun _ => rfl
  have hβ0_iso : β₀.adj.comp β₀ = Adjointable.id _ _ := Adjointable.ext fun x => by
    change U₀ (diagOp j₀.adj 1 (Ψ.symm (Ψ (diagOp j₀ 1 (U₀.symm x))))) = x
    rw [Ψ.left_inv, diagOp_comp_apply_fst, hj0_iso, h11, diagOp_id]
    exact U₀.right_inv x
  have hβ0_rng : β₀.comp β₀.adj = P₀ := Adjointable.ext fun x => by
    change Ψ (diagOp j₀ 1 (U₀.symm (U₀ (diagOp j₀.adj 1 (Ψ.symm x))))) = Ψ (diagOp P 1 (Ψ.symm x))
    rw [U₀.left_inv, diagOp_comp_apply_fst, hj0_rng]; rfl
  have hβ1_iso : β₁.adj.comp β₁ = Adjointable.id _ _ := Adjointable.ext fun x => by
    change U₁ (diagOp j₁.adj 1 (Ψ.symm (Ψ (diagOp j₁ 1 (U₁.symm x))))) = x
    rw [Ψ.left_inv, diagOp_comp_apply_fst, hj1_iso, h11, diagOp_id]
    exact U₁.right_inv x
  have hβ1_rng : β₁.comp β₁.adj = Q₀ := Adjointable.ext fun x => by
    change Ψ (diagOp j₁ 1 (U₁.symm (U₁ (diagOp j₁.adj 1 (Ψ.symm x))))) = Ψ (diagOp Q 1 (Ψ.symm x))
    rw [U₁.left_inv, diagOp_comp_apply_fst, hj1_rng]; rfl
  let S' := U₁.toAdjointable.comp ((diagOp (fredholmOp E) (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable)
  have hS'_eq : β₁.adj.comp β₀ = S' := Adjointable.ext fun x => by
    change U₁ (diagOp j₁.adj 1 (Ψ.symm (Ψ (diagOp j₀ 1 (U₀.symm x))))) =
      U₁ (diagOp (fredholmOp E) 1 (U₀.symm x))
    rw [Ψ.left_inv, diagOp_comp_apply_fst, hS_eq]; rfl
  have hP0_proj : IsStarProjection P₀ :=
    ⟨Adjointable.ext fun x => by
       change Ψ (diagOp P 1 (Ψ.symm (Ψ (diagOp P 1 (Ψ.symm x))))) = Ψ (diagOp P 1 (Ψ.symm x))
       rw [Ψ.left_inv, diagOp_comp_apply_fst, show P.comp P = P from hP.isIdempotentElem.eq]; rfl,
     Adjointable.ext fun x => by
       change (Ψ.toAdjointable.comp ((diagOp P 1).comp Ψ.symm.toAdjointable)).adj x = _
       rw [Adjointable.adj_comp, Adjointable.adj_comp, diagOp_adj,
         show P.adj = P from hP.isSelfAdjoint.star_eq,
         show (1 : Adjointable B (StdHilbert B) (StdHilbert B)).adj = 1 from Adjointable.adj_id]; rfl⟩
  have hQ0_proj : IsStarProjection Q₀ :=
    ⟨Adjointable.ext fun x => by
       change Ψ (diagOp Q 1 (Ψ.symm (Ψ (diagOp Q 1 (Ψ.symm x))))) = Ψ (diagOp Q 1 (Ψ.symm x))
       rw [Ψ.left_inv, diagOp_comp_apply_fst, show Q.comp Q = Q from hQ.isIdempotentElem.eq]; rfl,
     Adjointable.ext fun x => by
       change (Ψ.toAdjointable.comp ((diagOp Q 1).comp Ψ.symm.toAdjointable)).adj x = _
       rw [Adjointable.adj_comp, Adjointable.adj_comp, diagOp_adj,
         show Q.adj = Q from hQ.isSelfAdjoint.star_eq,
         show (1 : Adjointable B (StdHilbert B) (StdHilbert B)).adj = 1 from Adjointable.adj_id]; rfl⟩
  have hPQ_K : P₀ - Q₀ ∈ compactClosedStarIdeal B (StdHilbert B) := by
    have heq : P₀ - Q₀ = Ψ.toAdjointable.comp ((diagOp (P - Q) 0).comp Ψ.symm.toAdjointable) :=
      Adjointable.ext fun x => by
        rw [Adjointable.sub_apply, show P₀ x - Q₀ x = Ψ (diagOp P 1 (Ψ.symm x) - diagOp Q 1 (Ψ.symm x)) from (Ψ.toAdjointable.map_sub _ _).symm,
          ← Adjointable.sub_apply, ← diagOp_sub, sub_self]; rfl
    rw [heq]
    have hsub : P - Q ∈ compactClosedStarIdeal B (StdFinite n B) := by
      rw [show P - Q = unitizationMatAction n (p - q) from (map_sub _ _ _).symm]
      exact unitizationMatAction_sub_scalar_mem_compact n p
    exact comp_compact_comp_r _ _ (diagOp_mem_compact hsub (compactClosedStarIdeal _ _).zero_mem)
  have hP0_Q0 : DoubleAlg.diffK0 (idealEmbedding_compactIncl (B := B) (E := StdHilbert B))
      (fun (_ _ : Fin 1) => P₀ : Mat 1 (Adjointable B (StdHilbert B) (StdHilbert B)))
        (fun (_ _ : Fin 1) => Q₀ : Mat 1 (Adjointable B (StdHilbert B) (StdHilbert B)))
      (isStarProjection_mat1 hP0_proj)
      (isStarProjection_mat1 hQ0_proj)
      (fun _ _ => ⟨⟨P₀ - Q₀, hPQ_K⟩, rfl⟩) =
      (K0.compactEquiv B).symm (K0.classOfSubScalar p hp) :=
    diffK0_P0_Q0_eq hn_pos p hp P₀ Q₀ rfl rfl hP0_proj hQ0_proj hPQ_K
  rw [show KK.toK0 (KK.mk E) = fredholmIndexWith (fredholmOp E) (fredholmOp_left_compact E)
      (fredholmOp_right_compact E) U₀ U₁ from
    fredholmIndexWith_indep _ _ _ _ U₀ _ U₁]
  dsimp only [fredholmIndexWith]
  refine (K0.compactEquiv B).apply_eq_iff_eq_symm_apply.mpr ?_
  change _ = (K0.compactEquiv B).symm (K0.classOfSubScalar p hp)
  refine Eq.trans ?_ hP0_Q0
  have hL_S' : (β₁.adj.comp β₀).adj.comp (β₁.adj.comp β₀) - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B) := by
    have hcalc : (β₁.adj.comp β₀).adj.comp (β₁.adj.comp β₀) - Adjointable.id B (StdHilbert B) =
        β₀.adj.comp ((Q₀ - P₀).comp β₀) := by
      have h1 : (β₁.adj.comp β₀).adj.comp (β₁.adj.comp β₀) = β₀.adj.comp (Q₀.comp β₀) := by
        rw [Adjointable.adj_comp, Adjointable.adj_adj]
        refine Adjointable.ext fun x => ?_
        simp only [Adjointable.comp_apply]
        exact congrArg β₀.adj (congrArg (fun T => T (β₀ x)) hβ1_rng)
      have h2 : β₀.adj.comp (P₀.comp β₀) = Adjointable.id B (StdHilbert B) :=
        Adjointable.ext fun x => by
          rw [Adjointable.comp_apply, Adjointable.comp_apply,
            show P₀ (β₀ x) = β₀ (β₀.adj (β₀ x)) from congrArg (fun T => T (β₀ x)) hβ0_rng.symm,
            show β₀.adj (β₀ x) = x from congrArg (fun T => T x) hβ0_iso,
            show β₀.adj (β₀ x) = x from congrArg (fun T => T x) hβ0_iso]; rfl
      rw [h1, ← h2]
      exact Adjointable.ext fun x => by
        change β₀.adj (Q₀ (β₀ x)) - β₀.adj (P₀ (β₀ x)) = β₀.adj ((Q₀ - P₀) (β₀ x))
        rw [← β₀.adj.map_sub, Adjointable.sub_apply]
    rw [hcalc]
    have hQP_K : Q₀ - P₀ ∈ compactClosedStarIdeal B (StdHilbert B) := by
      rw [show Q₀ - P₀ = -(P₀ - Q₀) from (neg_sub P₀ Q₀).symm]
      exact (compactClosedStarIdeal B (StdHilbert B)).neg_mem hPQ_K
    exact comp_compact_comp_mem β₀.adj hQP_K β₀
  have hR_S' : (β₁.adj.comp β₀).comp (β₁.adj.comp β₀).adj - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B) := by
    have hcalc : (β₁.adj.comp β₀).comp (β₁.adj.comp β₀).adj - Adjointable.id B (StdHilbert B) =
        β₁.adj.comp ((P₀ - Q₀).comp β₁) := by
      have h1 : (β₁.adj.comp β₀).comp (β₁.adj.comp β₀).adj = β₁.adj.comp (P₀.comp β₁) := by
        rw [Adjointable.adj_comp β₁.adj β₀, Adjointable.adj_adj β₁]
        refine Adjointable.ext fun x => ?_
        simp only [Adjointable.comp_apply]
        exact congrArg β₁.adj (congrArg (fun T => T (β₁ x)) hβ0_rng)
      have h2 : β₁.adj.comp (Q₀.comp β₁) = Adjointable.id B (StdHilbert B) :=
        Adjointable.ext fun x => by
          rw [Adjointable.comp_apply, Adjointable.comp_apply,
            show Q₀ (β₁ x) = β₁ (β₁.adj (β₁ x)) from congrArg (fun T => T (β₁ x)) hβ1_rng.symm,
            show β₁.adj (β₁ x) = x from congrArg (fun T => T x) hβ1_iso,
            show β₁.adj (β₁ x) = x from congrArg (fun T => T x) hβ1_iso]; rfl
      rw [h1, ← h2]
      exact Adjointable.ext fun x => by
        change β₁.adj (P₀ (β₁ x)) - β₁.adj (Q₀ (β₁ x)) = β₁.adj ((P₀ - Q₀) (β₁ x))
        rw [← β₁.adj.map_sub, Adjointable.sub_apply]
    rw [hcalc]
    exact comp_compact_comp_mem β₁.adj hPQ_K β₁
  have hL_S'' : S'.adj.comp S' - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B) := by rwa [← hS'_eq]
  have hR_S'' : S'.comp S'.adj - Adjointable.id B (StdHilbert B) ∈
      compactClosedStarIdeal B (StdHilbert B) := by rwa [← hS'_eq]
  have h_u_eq : calkinUnitaryOfFredholm S' hL_S'' hR_S'' =
      calkinUnitaryOfFredholm (β₁.adj.comp β₀) hL_S' hR_S' :=
    Subtype.ext (congrArg (calkinMk B (StdHilbert B)) hS'_eq.symm)
  have h_arg_eq :
      (K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S' hL_S'' hR_S''))) =
      (K1.equivK1Unital (Calkin B (StdHilbert B))).symm
        (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm (β₁.adj.comp β₀) hL_S' hR_S'))) := by
    rw [h_u_eq]
  refine (congrArg _ h_arg_eq).trans ?_
  exact indexMap_partialIsom_eq_diffK0 β₀ β₁ P₀ Q₀ hβ0_iso hβ0_rng hβ1_iso hβ1_rng hP0_proj hQ0_proj hPQ_K hL_S' hR_S' 


private noncomputable def coreBimodule (E : KasparovBimodule ℂ B) : KasparovBimodule ℂ B :=
  let E0 := evenMod E
  let E1m := oddMod E
  let S := fredholmOp E
  { carrier := DirectSumMod B E0 E1m
    countablyGenerated := countablyGenerated_directSum B _
      (RangeProj.countablyGenerated E.countablyGenerated)
      (RangeProj.countablyGenerated E.countablyGenerated)
    grading := diagOp (Adjointable.id B E0) (-Adjointable.id B E1m)
    grading_adj := by rw [diagOp_adj]; exact Adjointable.ext fun _ => rfl
    grading_sq := by
      rw [diagOp_comp,
        show (Adjointable.id B E0).comp (Adjointable.id B E0) = Adjointable.id B E0 from
          Adjointable.ext fun _ => rfl,
        show (-Adjointable.id B E1m).comp (-Adjointable.id B E1m) =
          Adjointable.id B E1m from Adjointable.ext fun y => by
            change -(-y) = y; exact neg_neg y,
        diagOp_id]
    leftAct :=
      { toFun := fun c => c • Adjointable.id B (DirectSumMod B E0 E1m)
        map_smul' := fun c d => by simp [smul_smul]
        map_zero' := by simp
        map_add' := fun c d => by simp [add_smul]
        map_mul' := fun c d => by
          change (c * d) • Adjointable.id B (DirectSumMod B E0 E1m) =
            (c • Adjointable.id B (DirectSumMod B E0 E1m)).comp
              (d • Adjointable.id B (DirectSumMod B E0 E1m))
          rw [adj_smul_comp, adj_comp_smul, smul_smul]
          exact congrArg ((c * d) • ·) (Adjointable.ext fun _ => rfl)
        map_star' := fun c => by
          change star c • Adjointable.id B (DirectSumMod B E0 E1m) =
            (c • Adjointable.id B (DirectSumMod B E0 E1m)).adj
          rw [Adjointable.adj_smul, Adjointable.adj_id] }
    leftAct_even := fun c => Adjointable.ext fun p => by
      apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective; ext <;> simp [diagOp, blockOp]
    op := blockOp2 0 S.adj S 0
    op_odd := Adjointable.ext fun p => directSum_ext
      (by rw [Adjointable.comp_apply, blockOp2_fst_val, diagOp_snd_val,
            Adjointable.neg_apply, Adjointable.zero_apply, zero_add,
            Adjointable.neg_apply, Adjointable.comp_apply]
          show S.adj (-p.2) = -((diagOp (Adjointable.id B E0) (-Adjointable.id B E1m) (blockOp2 0 S.adj S 0 p)).1)
          rw [diagOp_fst_val, Adjointable.id_apply, blockOp2_fst_val, Adjointable.zero_apply, zero_add, S.adj.map_neg])
      (by rw [Adjointable.comp_apply, blockOp2_snd_val, diagOp_fst_val,
            Adjointable.id_apply, Adjointable.zero_apply, add_zero,
            Adjointable.neg_apply, Adjointable.comp_apply]
          show S p.1 = -((diagOp (Adjointable.id B E0) (-Adjointable.id B E1m) (blockOp2 0 S.adj S 0 p)).2)
          rw [diagOp_snd_val, Adjointable.neg_apply, Adjointable.id_apply, blockOp2_snd_val, Adjointable.zero_apply, add_zero, neg_neg])
    selfAdj_compact := fun c => by
      have h : (blockOp2 0 S.adj S 0).adj = blockOp2 0 S.adj S 0 :=
        Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ (E0 × E1m)).injective (Prod.ext rfl rfl)
      rw [h, sub_self]
      change (c • Adjointable.id B (DirectSumMod B E0 E1m)).comp 0 ∈ _
      rw [show (c • Adjointable.id B (DirectSumMod B E0 E1m)).comp 0 = 0 from
        Adjointable.ext fun _ => smul_zero c]
      exact (compactClosedStarIdeal B (DirectSumMod B E0 E1m)).zero_mem
    sq_sub_one_compact := fun c => by
      have h : (blockOp2 0 S.adj S 0).comp (blockOp2 0 S.adj S 0) -
          Adjointable.id B (DirectSumMod B E0 E1m) =
          diagOp (S.adj.comp S - Adjointable.id B E0) (S.comp S.adj - Adjointable.id B E1m) :=
        Adjointable.ext fun p =>
          (WithCStarModule.equiv Bᵐᵒᵖ (E0 × E1m)).injective (Prod.ext
            (by simp [blockOp2_fst_val, blockOp2_snd_val, diagOp_fst_val])
            (by simp [blockOp2_fst_val, blockOp2_snd_val, diagOp_snd_val]))
      change (c • Adjointable.id B (DirectSumMod B E0 E1m)).comp
          ((blockOp2 0 S.adj S 0).comp (blockOp2 0 S.adj S 0) - Adjointable.id B (DirectSumMod B E0 E1m)) ∈ _
      rw [h, adj_smul_comp, show (Adjointable.id B (DirectSumMod B E0 E1m)).comp
          (diagOp (S.adj.comp S - Adjointable.id B E0) (S.comp S.adj - Adjointable.id B E1m)) =
          diagOp (S.adj.comp S - Adjointable.id B E0) (S.comp S.adj - Adjointable.id B E1m) from
        Adjointable.ext fun _ => rfl]
      exact (compactClosedStarIdeal B (DirectSumMod B E0 E1m)).smul_mem c
        (diagOp_mem_compact (fredholmOp_left_compact E) (fredholmOp_right_compact E))
    comm_compact := fun c => by
      change (blockOp2 0 S.adj S 0).comp (c • Adjointable.id B (DirectSumMod B E0 E1m)) -
          (c • Adjointable.id B (DirectSumMod B E0 E1m)).comp (blockOp2 0 S.adj S 0) ∈ _
      rw [adj_comp_smul, adj_smul_comp,
        show (blockOp2 0 S.adj S 0).comp (Adjointable.id B (DirectSumMod B E0 E1m)) = blockOp2 0 S.adj S 0 from
          Adjointable.ext fun _ => rfl,
        show (Adjointable.id B (DirectSumMod B E0 E1m)).comp (blockOp2 0 S.adj S 0) = blockOp2 0 S.adj S 0 from
          Adjointable.ext fun _ => rfl,
        sub_self]
      exact (compactClosedStarIdeal B (DirectSumMod B E0 E1m)).zero_mem }

private lemma kasparov_mk_eq_core (E : KasparovBimodule ℂ B) :
    KK.mk E = KK.mk (coreBimodule E) := by
  -- Step 1: replace `E.op` by `F_sa = symmOp E`
  let P := E.leftAct 1
  have hP := leftAct_one_isStarProjection E
  let Fsa := symmOp E
  let E1 : KasparovBimodule ℂ B :=
    { E with
      op := Fsa
      op_odd := symmOp_odd E
      selfAdj_compact := fun c => by
        rw [symmOp_adj, sub_self, show (E.leftAct c).comp (0 : Adjointable B E.carrier E.carrier) = 0 from
          Adjointable.ext fun _ => (E.leftAct c).map_zero]
        exact (compactClosedStarIdeal B E.carrier).zero_mem
      sq_sub_one_compact := fun c => by
        have hc : E.leftAct c = c • P := by simpa [P, smul_eq_mul] using map_smul E.leftAct c (1 : ℂ)
        rw [hc, adj_smul_comp]
        exact (compactClosedStarIdeal _ _).smul_mem c (symmOp_sq_sub_one_left_compact E)
      comm_compact := fun c => by
        have hc : E.leftAct c = c • P := by simpa [P, smul_eq_mul] using map_smul E.leftAct c (1 : ℂ)
        rw [hc, adj_comp_smul, adj_smul_comp, ← smul_sub]
        exact (compactClosedStarIdeal _ _).smul_mem c (symmOp_comm_compact E) }
  have hE_E1 : KK.mk E = KK.mk E1 := Quotient.sound
    (KasparovBimodule.homotopic_replaceOp_of_compact E Fsa (symmOp_odd E)
      (fun c => by
        have hc : E.leftAct c = c • P := by simpa [P, smul_eq_mul] using map_smul E.leftAct c (1 : ℂ)
        rw [hc, adj_smul_comp]
        exact (compactClosedStarIdeal _ _).smul_mem c (symmOp_sub_op_left_compact E))
      (fun c => by
        have hc : E.leftAct c = c • P := by simpa [P, smul_eq_mul] using map_smul E.leftAct c (1 : ℂ)
        rw [hc, adj_comp_smul]
        have h := (compactClosedStarIdeal _ _).star_mem _ (symmOp_sub_op_left_compact E)
        change (P.comp (Fsa - E.op)).adj ∈ _ at h
        rw [Adjointable.adj_comp, (show (E.leftAct 1).adj = E.leftAct 1 from hP.isSelfAdjoint.star_eq), Adjointable.adj_sub, symmOp_adj] at h
        have h4 : (Fsa - E.op).comp P = -(Fsa - E.op.adj).comp P :=
          Adjointable.ext fun v => by
            simp only [Fsa, symmOp, Adjointable.comp_apply, Adjointable.sub_apply,
              Adjointable.smul_apply, Adjointable.add_apply, Adjointable.neg_apply]; module
        rw [h4]
        exact (compactClosedStarIdeal _ _).smul_mem c ((compactClosedStarIdeal _ _).neg_mem h)))
  -- Step 2: replace `Fsa` by `Fdiag = P Fsa P + (1 - P) Fsa (1 - P)`
  let Qp := Adjointable.id B E.carrier - P
  have hQp : IsStarProjection Qp := hP.one_sub
  let Fdiag := P.comp (Fsa.comp P) + Qp.comp (Fsa.comp Qp)
  have hFdiag_adj : Fdiag.adj = Fdiag := by
    dsimp only [Fdiag]
    rw [Adjointable.adj_add, Adjointable.adj_comp, Adjointable.adj_comp,
      Adjointable.adj_comp, Adjointable.adj_comp,
      show (E.leftAct 1).adj = E.leftAct 1 from hP.isSelfAdjoint.star_eq,
      show Qp.adj = Qp from hQp.isSelfAdjoint.star_eq, symmOp_adj]
    exact Adjointable.ext fun _ => rfl
  have hFdiag_odd : Fdiag.comp E.grading = -E.grading.comp Fdiag := by
    have hPc : P.comp E.grading = E.grading.comp P := E.leftAct_even 1
    have hQc : Qp.comp E.grading = E.grading.comp Qp := Adjointable.ext fun v => by
      change E.grading v - P (E.grading v) = E.grading (v - P v)
      have h1 : P (E.grading v) = E.grading (P v) := congrArg (fun T => T v) hPc
      rw [E.grading.map_sub, h1]
    have hFo := symmOp_odd E
    exact Adjointable.ext fun v => by
      have hP' : ∀ y, P (E.grading y) = E.grading (P y) := fun y => congrArg (fun T => T y) (hPc)
      have hQ' : ∀ y, Qp (E.grading y) = E.grading (Qp y) := fun y => congrArg (fun T => T y) (hQc)
      have hF' : ∀ y, Fsa (E.grading y) = -E.grading (Fsa y) := fun y => congrArg (fun T => T y) (hFo)
      change P (Fsa (P (E.grading v))) + Qp (Fsa (Qp (E.grading v))) =
        -E.grading (P (Fsa (P v)) + Qp (Fsa (Qp v)))
      rw [hP', hQ', hF', hF', P.map_neg, Qp.map_neg, hP', hQ', E.grading.map_add]
      abel
  have hdiff_L : P.comp (Fdiag - Fsa) ∈ compactClosedStarIdeal B E.carrier := by
    have heq : P.comp (Fdiag - Fsa) = (Fsa.comp P - P.comp Fsa).comp Qp :=
      Adjointable.ext fun v => by
        have hP1 : ∀ y, P (P y) = P y := fun y => congrArg (fun T => T y) (hP.isIdempotentElem.eq)
        have hPQ : ∀ y, P (Qp y) = 0 := fun y => by change P (y - P y) = 0; rw [P.map_sub, hP1, sub_self]
        change P (P (Fsa (P v)) + Qp (Fsa (Qp v)) - Fsa v) = Fsa (P (v - P v)) - P (Fsa (v - P v))
        rw [P.map_sub, P.map_add, hP1, hPQ, add_zero, Fsa.map_sub, P.map_sub, P.map_sub, hP1, sub_self, Fsa.map_zero, zero_sub, neg_sub]
    rw [heq]
    exact (compactClosedStarIdeal _ _).mul_mem_right (symmOp_comm_compact E) _
  have hdiff_R : (Fdiag - Fsa).comp P ∈ compactClosedStarIdeal B E.carrier := by
    have h := (compactClosedStarIdeal _ _).star_mem _ hdiff_L
    change (P.comp (Fdiag - Fsa)).adj ∈ _ at h
    rw [Adjointable.adj_comp, (show (E.leftAct 1).adj = E.leftAct 1 from hP.isSelfAdjoint.star_eq), Adjointable.adj_sub, hFdiag_adj, symmOp_adj] at h
    exact h
  let E2 : KasparovBimodule ℂ B :=
    { E1 with
      op := Fdiag
      op_odd := hFdiag_odd
      selfAdj_compact := fun c => by
        rw [hFdiag_adj, sub_self, show (E1.leftAct c).comp (0 : Adjointable B E.carrier E.carrier) = 0 from
          Adjointable.ext fun _ => (E1.leftAct c).map_zero]
        exact (compactClosedStarIdeal B E.carrier).zero_mem
      sq_sub_one_compact := fun c => by
        have hc : E1.leftAct c = c • P := by simpa [E1, P, smul_eq_mul] using map_smul E.leftAct c (1 : ℂ)
        rw [hc, adj_smul_comp]
        have hdecomp : P.comp (Fdiag.comp Fdiag - Adjointable.id _ _) =
            (P.comp (Fdiag - Fsa)).comp Fdiag +
            (P.comp Fsa - Fsa.comp P).comp (Fdiag - Fsa) +
            Fsa.comp (P.comp (Fdiag - Fsa)) +
            P.comp (Fsa.comp Fsa - Adjointable.id _ _) :=
          Adjointable.ext fun v => by
            change P (Fdiag (Fdiag v) - v) =
              P (Fdiag (Fdiag v) - Fsa (Fdiag v)) +
              (P (Fsa (Fdiag v - Fsa v)) - Fsa (P (Fdiag v - Fsa v))) +
              Fsa (P (Fdiag v - Fsa v)) +
              P (Fsa (Fsa v) - v)
            simp only [P.map_sub, Fsa.map_sub]; abel
        rw [hdecomp]
        exact (compactClosedStarIdeal _ _).smul_mem c
          ((compactClosedStarIdeal _ _).add_mem
            ((compactClosedStarIdeal _ _).add_mem
              ((compactClosedStarIdeal _ _).add_mem
                ((compactClosedStarIdeal _ _).mul_mem_right hdiff_L _)
                ((compactClosedStarIdeal _ _).mul_mem_right
                  (by simpa only [neg_sub] using (compactClosedStarIdeal _ _).neg_mem (symmOp_comm_compact E)) _))
              ((compactClosedStarIdeal _ _).mul_mem_left _ hdiff_L))
            (symmOp_sq_sub_one_left_compact E))
      comm_compact := fun c => by
        have hc : E1.leftAct c = c • P := by simpa [E1, P, smul_eq_mul] using map_smul E.leftAct c (1 : ℂ)
        rw [hc, adj_comp_smul, adj_smul_comp, ← smul_sub]
        have hzero : Fdiag.comp P - P.comp Fdiag = 0 := Adjointable.ext fun v => by
          have hP1 : ∀ y, P (P y) = P y := fun y => congrArg (fun T => T y) (hP.isIdempotentElem.eq)
          have hPQ : ∀ y, P (Qp y) = 0 := fun y => by change P (y - P y) = 0; rw [P.map_sub, hP1, sub_self]
          have hQP : ∀ y, Qp (P y) = 0 := fun y => by change P y - P (P y) = 0; rw [hP1, sub_self]
          change (P (Fsa (P (P v))) + Qp (Fsa (Qp (P v)))) - P (P (Fsa (P v)) + Qp (Fsa (Qp v))) = 0
          rw [hP1, hQP, Fsa.map_zero, Qp.map_zero, add_zero, P.map_add, hP1, hPQ, add_zero, sub_self]
        rw [hzero, smul_zero]; exact (compactClosedStarIdeal _ _).zero_mem }
  have hE1_E2 : KK.mk E1 = KK.mk E2 := Quotient.sound
    (KasparovBimodule.homotopic_replaceOp_of_compact E1 Fdiag hFdiag_odd
      (fun c => by
        have hc : E1.leftAct c = c • P := by simpa [E1, P, smul_eq_mul] using map_smul E.leftAct c (1 : ℂ)
        rw [hc, adj_smul_comp]; exact (compactClosedStarIdeal _ _).smul_mem c hdiff_L)
      (fun c => by
        have hc : E1.leftAct c = c • P := by simpa [E1, P, smul_eq_mul] using map_smul E.leftAct c (1 : ℂ)
        rw [hc, adj_comp_smul]; exact (compactClosedStarIdeal _ _).smul_mem c hdiff_R))
  -- Step 3: split `E2` as `(evenMod E ⊕ oddMod E) ⊕ RangeProj Qp` (last summand degenerate!)
  let E0 := evenMod E
  let E1m := oddMod E
  let S := fredholmOp E
  let Ecore : KasparovBimodule ℂ B := coreBimodule E
  let Eker : KasparovBimodule ℂ B :=
    { carrier := RangeProj Qp hQp
      countablyGenerated := RangeProj.countablyGenerated E.countablyGenerated
      grading := (RangeProj.incl Qp hQp).adj.comp (E.grading.comp (RangeProj.incl Qp hQp))
      grading_adj := Adjointable.ext fun v => RangeProj.ext (by
        change Qp (E.grading.adj v.1) = Qp (E.grading v.1); rw [E.grading_adj])
      grading_sq := Adjointable.ext fun v => RangeProj.ext (by
        have hQc : ∀ y, Qp (E.grading y) = E.grading (Qp y) := fun y => by
          change E.grading y - P (E.grading y) = E.grading (y - P y)
          rw [E.grading.map_sub]
          exact congrArg (E.grading y - ·) (congrArg (fun T : Adjointable B E.carrier E.carrier => T y) (E.leftAct_even 1))
        change Qp (E.grading (Qp (E.grading v.1))) = v.1
        rw [← hQc (E.grading v.1),
          show Qp (Qp (E.grading (E.grading v.1))) = Qp (E.grading (E.grading v.1)) from
            congrArg (fun T : Adjointable B E.carrier E.carrier => T _) hQp.isIdempotentElem.eq,
          show E.grading (E.grading v.1) = v.1 from congrArg (fun T : Adjointable B E.carrier E.carrier => T v.1) E.grading_sq, v.2])
      leftAct := 0
      leftAct_even := fun _ => Adjointable.ext fun _ => RangeProj.ext (by
        change (0 : E.carrier) = Qp (E.grading 0)
        rw [E.grading.map_zero, Qp.map_zero])
      op := (RangeProj.incl Qp hQp).adj.comp (Fsa.comp (RangeProj.incl Qp hQp))
      op_odd := Adjointable.ext fun v => RangeProj.ext (by
        have hQc : ∀ y, Qp (E.grading y) = E.grading (Qp y) := fun y => by
          change E.grading y - P (E.grading y) = E.grading (y - P y)
          rw [E.grading.map_sub]
          exact congrArg (E.grading y - ·) (congrArg (fun T : Adjointable B E.carrier E.carrier => T y) (E.leftAct_even 1))
        change Qp (Fsa (Qp (E.grading v.1))) = -Qp (E.grading (Qp (Fsa v.1)))
        rw [hQc v.1, v.2,
          show Fsa (E.grading v.1) = -E.grading (Fsa v.1) from congrArg (fun T : Adjointable B E.carrier E.carrier => T v.1) (symmOp_odd E),
          Qp.map_neg, ← hQc (Fsa v.1),
          show Qp (Qp (E.grading (Fsa v.1))) = Qp (E.grading (Fsa v.1)) from
            congrArg (fun T : Adjointable B E.carrier E.carrier => T _) hQp.isIdempotentElem.eq])
      selfAdj_compact := fun c => by
        rw [show ((0 : ℂ →⋆ₙₐ[ℂ] Adjointable B (RangeProj Qp hQp) (RangeProj Qp hQp)) c).comp _ = 0 from
          Adjointable.ext fun _ => rfl]
        exact (compactClosedStarIdeal _ _).zero_mem
      sq_sub_one_compact := fun c => by
        rw [show ((0 : ℂ →⋆ₙₐ[ℂ] Adjointable B (RangeProj Qp hQp) (RangeProj Qp hQp)) c).comp _ = 0 from
          Adjointable.ext fun _ => rfl]
        exact (compactClosedStarIdeal _ _).zero_mem
      comm_compact := fun c => by
        let T0 : Adjointable B (RangeProj Qp hQp) (RangeProj Qp hQp) :=
          (RangeProj.incl Qp hQp).adj.comp (Fsa.comp (RangeProj.incl Qp hQp))
        rw [show T0.comp ((0 : ℂ →⋆ₙₐ[ℂ] Adjointable B (RangeProj Qp hQp) (RangeProj Qp hQp)) c) -
            ((0 : ℂ →⋆ₙₐ[ℂ] Adjointable B (RangeProj Qp hQp) (RangeProj Qp hQp)) c).comp T0 = 0 from
          Adjointable.ext fun _ => by change T0 0 - 0 = 0; rw [T0.map_zero, sub_self]]
        exact (compactClosedStarIdeal _ _).zero_mem }
  have hEker_deg : Eker.IsDegenerate := fun c =>
    ⟨Adjointable.ext fun _ => rfl, Adjointable.ext fun _ => rfl,
      Adjointable.ext fun _ => by change Eker.op 0 - 0 = 0; rw [Eker.op.map_zero, sub_self]⟩
  have hE2_split : KasparovBimodule.UnitaryEquiv E2 (Ecore.directSum Eker) := by
    let U : AdjointableEquiv B E.carrier (DirectSumMod B (DirectSumMod B E0 E1m) (RangeProj Qp hQp)) :=
      { toAdjointable :=
          { toFun := fun v =>
              (WithCStarModule.equiv Bᵐᵒᵖ _).symm
                ((WithCStarModule.equiv Bᵐᵒᵖ _).symm
                  (⟨evenProj E v, congrArg (fun T => T v) (evenProj_isStarProjection E).isIdempotentElem.eq⟩,
                   ⟨oddProj E v, congrArg (fun T => T v) (oddProj_isStarProjection E).isIdempotentElem.eq⟩),
                 ⟨Qp v, congrArg (fun T => T v) hQp.isIdempotentElem.eq⟩)
            adjointFun := fun p =>
              let ab := WithCStarModule.equiv Bᵐᵒᵖ _ p
              let cd := WithCStarModule.equiv Bᵐᵒᵖ _ ab.1
              cd.1.1 + cd.2.1 + ab.2.1
            inner_map_left := fun v p => by
              let ab := WithCStarModule.equiv Bᵐᵒᵖ _ p
              let cd := WithCStarModule.equiv Bᵐᵒᵖ _ ab.1
              change innerR B (evenProj E v) cd.1.1 + innerR B (oddProj E v) cd.2.1 +
                  innerR B (Qp v) ab.2.1 = innerR B v (cd.1.1 + cd.2.1 + ab.2.1)
              have hEV : innerR B (evenProj E v) cd.1.1 = innerR B v cd.1.1 := by
                rw [(evenProj E).inner_map_left]
                change innerR B v ((evenProj E).adj cd.1.1) = innerR B v cd.1.1
                rw [show (evenProj E).adj = evenProj E from (evenProj_isStarProjection E).isSelfAdjoint.star_eq, cd.1.2]
              have hOD : innerR B (oddProj E v) cd.2.1 = innerR B v cd.2.1 := by
                rw [(oddProj E).inner_map_left]
                change innerR B v ((oddProj E).adj cd.2.1) = innerR B v cd.2.1
                rw [show (oddProj E).adj = oddProj E from (oddProj_isStarProjection E).isSelfAdjoint.star_eq, cd.2.2]
              have hQP : innerR B (Qp v) ab.2.1 = innerR B v ab.2.1 := by
                rw [Qp.inner_map_left]
                change innerR B v (Qp.adj ab.2.1) = innerR B v ab.2.1
                rw [show Qp.adj = Qp from hQp.isSelfAdjoint.star_eq, ab.2.2]
              rw [hEV, hOD, hQP, ← innerR_add_right, ← innerR_add_right] }
        adj_comp_self := Adjointable.ext fun v => by
          change evenProj E v + oddProj E v + (v - P v) = v
          have hsum : evenProj E v + oddProj E v = P v := by
            change (2 : ℂ)⁻¹ • (P v + P (E.grading v)) + (2 : ℂ)⁻¹ • (P v - P (E.grading v)) = P v
            rw [← smul_add, show P v + P (E.grading v) + (P v - P (E.grading v)) = (2 : ℂ) • P v by rw [two_smul]; abel,
              smul_smul]; norm_num
          rw [hsum]; abel
        self_comp_adj := Adjointable.ext fun p => by
          let ab := WithCStarModule.equiv Bᵐᵒᵖ _ p
          let cd := WithCStarModule.equiv Bᵐᵒᵖ _ ab.1
          have hP1 : ∀ z, P (P z) = P z := fun z => congrArg (fun T => T z) hP.isIdempotentElem.eq
          have hc : ∀ z, P (E.grading z) = E.grading (P z) := fun z => congrArg (fun T => T z) (E.leftAct_even 1)
          have hg : ∀ z, E.grading (E.grading z) = z := fun z => congrArg (fun T => T z) E.grading_sq
          have hev_od : evenProj E cd.2.1 = 0 := by
            rw [← cd.2.2]
            change (2 : ℂ)⁻¹ • (P ((2 : ℂ)⁻¹ • (P cd.2.1 - P (E.grading cd.2.1))) +
              P (E.grading ((2 : ℂ)⁻¹ • (P cd.2.1 - P (E.grading cd.2.1))))) = 0
            have hPgP : P (E.grading (P cd.2.1)) = P (E.grading cd.2.1) := by rw [hc, hP1, ← hc]
            have hPgPg : P (E.grading (P (E.grading cd.2.1))) = P cd.2.1 := by rw [hc, hP1, ← hc, hg]
            rw [P.map_smul, P.map_sub, E.grading.map_smul, E.grading.map_sub, P.map_smul, P.map_sub,
              hP1, hP1, hPgP, hPgPg, ← smul_add,
              show (P cd.2.1 - P (E.grading cd.2.1)) + (P (E.grading cd.2.1) - P cd.2.1) = 0 by abel,
              smul_zero, smul_zero]
          have hod_ev : oddProj E cd.1.1 = 0 := by
            rw [← cd.1.2]
            change (2 : ℂ)⁻¹ • (P ((2 : ℂ)⁻¹ • (P cd.1.1 + P (E.grading cd.1.1))) -
              P (E.grading ((2 : ℂ)⁻¹ • (P cd.1.1 + P (E.grading cd.1.1))))) = 0
            have hPgP : P (E.grading (P cd.1.1)) = P (E.grading cd.1.1) := by rw [hc, hP1, ← hc]
            have hPgPg : P (E.grading (P (E.grading cd.1.1))) = P cd.1.1 := by rw [hc, hP1, ← hc, hg]
            rw [P.map_smul, P.map_add, E.grading.map_smul, E.grading.map_add, P.map_smul, P.map_add,
              hP1, hP1, hPgP, hPgPg, ← smul_sub,
              show (P cd.1.1 + P (E.grading cd.1.1)) - (P (E.grading cd.1.1) + P cd.1.1) = 0 by abel,
              smul_zero, smul_zero]
          have hPQp : P ab.2.1 = 0 := by
            rw [← ab.2.2]; change P (ab.2.1 - P ab.2.1) = 0
            rw [P.map_sub, hP1, sub_self]
          have hev_Qp : evenProj E ab.2.1 = 0 := by
            have hP1' : P (E.grading ab.2.1) = 0 := by rw [hc, hPQp, E.grading.map_zero]
            change (2 : ℂ)⁻¹ • (P ab.2.1 + P (E.grading ab.2.1)) = 0
            rw [hPQp, hP1', add_zero, smul_zero]
          have hod_Qp : oddProj E ab.2.1 = 0 := by
            have hP1' : P (E.grading ab.2.1) = 0 := by rw [hc, hPQp, E.grading.map_zero]
            change (2 : ℂ)⁻¹ • (P ab.2.1 - P (E.grading ab.2.1)) = 0
            rw [hPQp, hP1', sub_zero, smul_zero]
          have hQp_ev : Qp cd.1.1 = 0 := by
            change cd.1.1 - P cd.1.1 = 0; rw [evenMod_leftAct E cd.1, sub_self]
          have hQp_od : Qp cd.2.1 = 0 := by
            change cd.2.1 - P cd.2.1 = 0; rw [oddMod_leftAct E cd.2, sub_self]
          apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
          refine Prod.ext ?_ (RangeProj.ext ?_)
          · apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
            refine Prod.ext (RangeProj.ext ?_) (RangeProj.ext ?_)
            · change evenProj E (cd.1.1 + cd.2.1 + ab.2.1) = cd.1.1
              rw [(evenProj E).map_add, (evenProj E).map_add, cd.1.2, hev_od, hev_Qp, add_zero, add_zero]
            · change oddProj E (cd.1.1 + cd.2.1 + ab.2.1) = cd.2.1
              rw [(oddProj E).map_add, (oddProj E).map_add, hod_ev, cd.2.2, hod_Qp, zero_add, add_zero]
          · change Qp (cd.1.1 + cd.2.1 + ab.2.1) = ab.2.1
            rw [Qp.map_add, Qp.map_add, hQp_ev, hQp_od, ab.2.2, zero_add, zero_add] }
    dsimp only [Ecore, coreBimodule]
    refine ⟨U, ?_, ?_, ?_⟩
    · exact Adjointable.ext fun (v : E.carrier) => by
        dsimp only [Adjointable.comp_apply]
        have hgs : E.grading (E.grading v) = v := congrArg (fun T : Adjointable B E.carrier E.carrier => T v) E.grading_sq
        have hQc : ∀ y, Qp (E.grading y) = E.grading (Qp y) := fun y => by
          change E.grading y - P (E.grading y) = E.grading (y - P y)
          rw [E.grading.map_sub]
          exact congrArg (E.grading y - ·)
            (congrArg (fun T : Adjointable B E.carrier E.carrier => T y) (E.leftAct_even 1))
        refine directSum_ext (B := B) (E₁ := Ecore.carrier) (E₂ := Eker.carrier) ?_ (RangeProj.ext (hq := hQp) ?_)
        · refine directSum_ext (B := B) (E₁ := E0) (E₂ := E1m)
            (RangeProj.ext (hq := evenProj_isStarProjection E) ?_)
            (RangeProj.ext (hq := oddProj_isStarProjection E) ?_)
          · simp only [U, E2, Ecore, Eker, KasparovBimodule.directSum, diagOp, blockOp,
              Adjointable.add_apply, Adjointable.zero_apply, Adjointable.id_apply,
              add_zero, zero_add, Equiv.apply_symm_apply]
            change (2 : ℂ)⁻¹ • (P (E.grading v) + P (E.grading (E.grading v))) = (2 : ℂ)⁻¹ • (P v + P (E.grading v))
            rw [hgs, add_comm]
          · simp only [U, E2, Ecore, Eker, KasparovBimodule.directSum, diagOp, blockOp,
              Adjointable.add_apply, Adjointable.zero_apply, Adjointable.id_apply,
              Adjointable.neg_apply, add_zero, zero_add, Equiv.apply_symm_apply]
            change (2 : ℂ)⁻¹ • (P (E.grading v) - P (E.grading (E.grading v))) = -((2 : ℂ)⁻¹ • (P v - P (E.grading v)))
            rw [hgs, ← smul_neg, neg_sub]
        · simp only [U, E2, Ecore, Eker, KasparovBimodule.directSum, diagOp, blockOp,
            Adjointable.add_apply, Adjointable.zero_apply, add_zero, zero_add, Equiv.apply_symm_apply]
          change Qp (E.grading v) = Qp (E.grading (Qp v))
          rw [← hQc]
          exact (congrArg (fun T : Adjointable B E.carrier E.carrier => T (E.grading v)) hQp.isIdempotentElem.eq).symm
    · intro c; exact Adjointable.ext fun (v : E.carrier) => by
        have hc : E.leftAct c = c • P := by simpa [P, smul_eq_mul] using map_smul E.leftAct c (1 : ℂ)
        have hP1 : ∀ z, P (P z) = P z := fun z => congrArg (fun T : Adjointable B E.carrier E.carrier => T z) hP.isIdempotentElem.eq
        have hle : ∀ z, P (E.grading z) = E.grading (P z) := fun z => congrArg (fun T : Adjointable B E.carrier E.carrier => T z) (E.leftAct_even 1)
        dsimp only [Adjointable.comp_apply]
        refine directSum_ext (B := B) (E₁ := Ecore.carrier) (E₂ := Eker.carrier) ?_ (RangeProj.ext (hq := hQp) ?_)
        · refine directSum_ext (B := B) (E₁ := E0) (E₂ := E1m)
            (RangeProj.ext (hq := evenProj_isStarProjection E) ?_)
            (RangeProj.ext (hq := oddProj_isStarProjection E) ?_)
          · simp only [U, E2, Ecore, Eker, KasparovBimodule.directSum, diagOp, blockOp,
              Adjointable.add_apply, Adjointable.zero_apply, Adjointable.smul_apply,
              Adjointable.id_apply, add_zero, zero_add, Equiv.apply_symm_apply]
            change evenProj E (E.leftAct c v) = c • evenProj E v
            rw [hc]; change (2 : ℂ)⁻¹ • (P (c • P v) + P (E.grading (c • P v))) = c • ((2 : ℂ)⁻¹ • (P v + P (E.grading v)))
            rw [P.map_smul, E.grading.map_smul, P.map_smul, hP1, hle, hP1, ← hle, ← smul_add, smul_comm]
          · simp only [U, E2, Ecore, Eker, KasparovBimodule.directSum, diagOp, blockOp,
              Adjointable.add_apply, Adjointable.zero_apply, Adjointable.smul_apply,
              Adjointable.id_apply, add_zero, zero_add, Equiv.apply_symm_apply]
            change oddProj E (E.leftAct c v) = c • oddProj E v
            rw [hc]; change (2 : ℂ)⁻¹ • (P (c • P v) - P (E.grading (c • P v))) = c • ((2 : ℂ)⁻¹ • (P v - P (E.grading v)))
            rw [P.map_smul, E.grading.map_smul, P.map_smul, hP1, hle, hP1, ← hle, ← smul_sub, smul_comm]
        · simp only [U, E2, Ecore, Eker, KasparovBimodule.directSum, diagOp, blockOp,
            Adjointable.add_apply, Adjointable.zero_apply, add_zero, zero_add, Equiv.apply_symm_apply]
          change Qp (E.leftAct c v) = 0
          rw [hc]; change c • P v - P (c • P v) = 0; rw [P.map_smul, hP1, sub_self]
    · exact Adjointable.ext fun (v : E.carrier) => by
        have hP1 : ∀ z, P (P z) = P z := fun z => congrArg (fun T : Adjointable B E.carrier E.carrier => T z) hP.isIdempotentElem.eq
        have hle : ∀ z, P (E.grading z) = E.grading (P z) := fun z => congrArg (fun T : Adjointable B E.carrier E.carrier => T z) (E.leftAct_even 1)
        have hPQ : ∀ z, P (Qp z) = 0 := fun z => by change P (z - P z) = 0; rw [P.map_sub, hP1, sub_self]
        have hQP : ∀ z, Qp (P z) = 0 := fun z => by change P z - P (P z) = 0; rw [hP1, sub_self]
        have hQp1 : ∀ z, Qp (Qp z) = Qp z := fun z => congrArg (fun T : Adjointable B E.carrier E.carrier => T z) hQp.isIdempotentElem.eq
        have hsum : P v = evenProj E v + oddProj E v := by
          change P v = (2 : ℂ)⁻¹ • (P v + P (E.grading v)) + (2 : ℂ)⁻¹ • (P v - P (E.grading v))
          rw [← smul_add, show P v + P (E.grading v) + (P v - P (E.grading v)) = (2 : ℂ) • P v by rw [two_smul]; abel, smul_smul]; norm_num
        have hFodd : ∀ z, E.grading (Fsa z) = -Fsa (E.grading z) := fun z => by
          have h := congrArg (fun T : Adjointable B E.carrier E.carrier => T z) (symmOp_odd E)
          exact neg_eq_iff_eq_neg.mp h.symm
        dsimp only [Adjointable.comp_apply]
        refine directSum_ext (B := B) (E₁ := Ecore.carrier) (E₂ := Eker.carrier) ?_ (RangeProj.ext (hq := hQp) ?_)
        · refine directSum_ext (B := B) (E₁ := E0) (E₂ := E1m)
            (RangeProj.ext (hq := evenProj_isStarProjection E) ?_)
            (RangeProj.ext (hq := oddProj_isStarProjection E) ?_)
          · simp only [U, E2, Ecore, Eker, KasparovBimodule.directSum, diagOp, blockOp, blockOp2,
              Adjointable.add_apply, Adjointable.zero_apply, add_zero, zero_add,
              Equiv.apply_symm_apply, directSum_symm_fst, directSum_symm_snd]
            have hEv_F_Ev : ∀ z, evenProj E (Fsa (evenProj E z)) = 0 := fun z => by
              have h1 : E.grading (Fsa (evenProj E z)) = -Fsa (evenProj E z) := by
                rw [hFodd, evenMod_grading E ⟨evenProj E z, congrArg (fun T : Adjointable B E.carrier E.carrier => T z) ((evenProj_isStarProjection E).isIdempotentElem.eq)⟩]
              change (2 : ℂ)⁻¹ • (P (Fsa (evenProj E z)) + P (E.grading (Fsa (evenProj E z)))) = 0
              rw [h1, P.map_neg, add_neg_cancel, smul_zero]
            have hEvQ : ∀ z, evenProj E (Qp z) = 0 := fun z => by
              have hP1' : P (E.grading (Qp z)) = 0 := by rw [hle]; change E.grading (P (z - P z)) = 0; rw [P.map_sub, hP1, sub_self, E.grading.map_zero]
              change (2 : ℂ)⁻¹ • (P (Qp z) + P (E.grading (Qp z))) = 0; rw [hPQ, hP1', add_zero, smul_zero]
            have hEvP : ∀ z, evenProj E (P z) = evenProj E z := fun z => by
              have hP1' : P (E.grading (P z)) = P (E.grading z) := by rw [hle, hP1, ← hle]
              change (2 : ℂ)⁻¹ • (P (P z) + P (E.grading (P z))) = (2 : ℂ)⁻¹ • (P z + P (E.grading z)); rw [hP1, hP1']
            have hSadj : ∀ w : E1m, (S.adj w).1 = evenProj E (Fsa w.1) := fun w => by
              change evenProj E ((symmOp E).adj w.1) = evenProj E (Fsa w.1)
              rw [symmOp_adj E]
            have hv_odd : oddProj E (oddProj E v) = oddProj E v := by
              have h := congrArg (fun T : Adjointable B E.carrier E.carrier => T v)
                (oddProj_isStarProjection E).isIdempotentElem.eq
              exact h
            change evenProj E (P (Fsa (P v)) + Qp (Fsa (Qp v))) = (S.adj ⟨oddProj E v, hv_odd⟩).1
            refine Eq.trans ?_ (hSadj ⟨oddProj E v, hv_odd⟩).symm
            rw [(evenProj E).map_add, hEvQ, add_zero, hEvP, hsum, Fsa.map_add, (evenProj E).map_add, hEv_F_Ev, zero_add]
          · simp only [U, E2, Ecore, Eker, KasparovBimodule.directSum, diagOp, blockOp, blockOp2,
              Adjointable.add_apply, Adjointable.zero_apply, add_zero, zero_add,
              Equiv.apply_symm_apply, directSum_symm_fst, directSum_symm_snd]
            have hOd_F_Od : ∀ z, oddProj E (Fsa (oddProj E z)) = 0 := fun z => by
              have h1 : E.grading (Fsa (oddProj E z)) = Fsa (oddProj E z) := by
                rw [hFodd, oddMod_grading E ⟨oddProj E z, congrArg (fun T : Adjointable B E.carrier E.carrier => T z) ((oddProj_isStarProjection E).isIdempotentElem.eq)⟩,
                  Fsa.map_neg, neg_neg]
              change (2 : ℂ)⁻¹ • (P (Fsa (oddProj E z)) - P (E.grading (Fsa (oddProj E z)))) = 0
              rw [h1, sub_self, smul_zero]
            have hOdQ : ∀ z, oddProj E (Qp z) = 0 := fun z => by
              have hP1' : P (E.grading (Qp z)) = 0 := by rw [hle]; change E.grading (P (z - P z)) = 0; rw [P.map_sub, hP1, sub_self, E.grading.map_zero]
              change (2 : ℂ)⁻¹ • (P (Qp z) - P (E.grading (Qp z))) = 0; rw [hPQ, hP1', sub_self, smul_zero]
            have hOdP : ∀ z, oddProj E (P z) = oddProj E z := fun z => by
              have hP1' : P (E.grading (P z)) = P (E.grading z) := by rw [hle, hP1, ← hle]
              change (2 : ℂ)⁻¹ • (P (P z) - P (E.grading (P z))) = (2 : ℂ)⁻¹ • (P z - P (E.grading z)); rw [hP1, hP1']
            change oddProj E (P (Fsa (P v)) + Qp (Fsa (Qp v))) = oddProj E (Fsa (evenProj E v))
            rw [(oddProj E).map_add, hOdQ, add_zero, hOdP, hsum, Fsa.map_add, (oddProj E).map_add, hOd_F_Od, add_zero]
        · simp only [U, E2, Ecore, Eker, KasparovBimodule.directSum, diagOp, blockOp,
            Adjointable.add_apply, Adjointable.zero_apply, add_zero, zero_add, Equiv.apply_symm_apply]
          change Qp (P (Fsa (P v)) + Qp (Fsa (Qp v))) = Qp (Fsa (Qp v))
          rw [Qp.map_add, hQP, zero_add, hQp1]
  rw [hE_E1, hE1_E2, KK.mk_eq_of_unitaryEquiv hE2_split, KK.mk_directSum,
    KK.mk_zero_of_isDegenerate hEker_deg, add_zero]

private lemma adjointable_map_sum {E F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    {ι : Type*} (T : Adjointable B E F) (s : Finset ι) (f : ι → E) :
    T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, T.map_add, Finset.sum_insert ha, ih]

private lemma adjointable_sum_apply {E F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    {ι : Type*} (s : Finset ι) (f : ι → Adjointable B E F) (v : E) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Adjointable.add_apply, Finset.sum_insert ha, ih]

private lemma equiv_pi_add {M : Type v} [AddCommGroup M] {k : ℕ}
    (x y : WithCStarModule Bᵐᵒᵖ (Fin k → M)) :
    WithCStarModule.equiv Bᵐᵒᵖ (Fin k → M) (x + y) =
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → M) x + WithCStarModule.equiv Bᵐᵒᵖ (Fin k → M) y := rfl

private lemma equiv_pi_sub {M : Type v} [AddCommGroup M] {k : ℕ}
    (x y : WithCStarModule Bᵐᵒᵖ (Fin k → M)) :
    WithCStarModule.equiv Bᵐᵒᵖ (Fin k → M) (x - y) =
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → M) x - WithCStarModule.equiv Bᵐᵒᵖ (Fin k → M) y := rfl

private lemma equiv_pi_sum {M : Type v} [AddCommGroup M] {k : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → WithCStarModule Bᵐᵒᵖ (Fin k → M)) :
    WithCStarModule.equiv Bᵐᵒᵖ (Fin k → M) (∑ i ∈ s, f i) =
      ∑ i ∈ s, WithCStarModule.equiv Bᵐᵒᵖ (Fin k → M) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, equiv_pi_add, Finset.sum_insert ha, ih]

private noncomputable def mkFinOp {k : ℕ}
    (M : Mat k (Adjointable B (StdHilbert B) (StdHilbert B))) :
    Adjointable B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
      (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) where
  toFun v := (WithCStarModule.equiv Bᵐᵒᵖ _).symm fun i =>
    ∑ j : Fin k, M i j (WithCStarModule.equiv Bᵐᵒᵖ _ v j)
  adjointFun v := (WithCStarModule.equiv Bᵐᵒᵖ _).symm fun i =>
    ∑ j : Fin k, (M j i).adj (WithCStarModule.equiv Bᵐᵒᵖ _ v j)
  inner_map_left v w := by
    let f : Fin k → StdHilbert B := WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v
    let g : Fin k → StdHilbert B := WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) w
    simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.equiv_symm_pi_apply,
      Finset.unop_sum]
    change ∑ i : Fin k, innerR B (∑ j : Fin k, M i j (f j)) (g i) =
      ∑ j : Fin k, innerR B (f j) (∑ i : Fin k, (M i j).adj (g i))
    calc ∑ i : Fin k, innerR B (∑ j : Fin k, M i j (f j)) (g i)
        = ∑ i : Fin k, ∑ j : Fin k, innerR B (M i j (f j)) (g i) :=
          Finset.sum_congr rfl fun i _ => innerR_sum_left Finset.univ (fun j => M i j (f j)) (g i)
      _ = ∑ j : Fin k, ∑ i : Fin k, innerR B (M i j (f j)) (g i) := Finset.sum_comm
      _ = ∑ j : Fin k, ∑ i : Fin k, innerR B (f j) ((M i j).adj (g i)) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => (M i j).inner_map_left (f j) (g i)
      _ = ∑ j : Fin k, innerR B (f j) (∑ i : Fin k, (M i j).adj (g i)) :=
          Finset.sum_congr rfl fun j _ => (innerR_sum_right Finset.univ (f j) (fun i => (M i j).adj (g i))).symm

private def finInl {k : ℕ} (i : Fin k) :
    Adjointable B (StdHilbert B) (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) where
  toFun v := (WithCStarModule.equiv Bᵐᵒᵖ _).symm fun j => if j = i then v else 0
  adjointFun w := WithCStarModule.equiv Bᵐᵒᵖ _ w i
  inner_map_left v w := by
    simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.equiv_symm_pi_apply,
      Finset.unop_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma mkFinOp_apply_coord {k : ℕ}
    (M : Mat k (Adjointable B (StdHilbert B) (StdHilbert B)))
    (v : WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) (i : Fin k) :
    WithCStarModule.equiv Bᵐᵒᵖ _ (mkFinOp M v) i =
      ∑ j : Fin k, M i j (WithCStarModule.equiv Bᵐᵒᵖ _ v j) :=
  WithCStarModule.equiv_symm_pi_apply _ i

private lemma finInl_apply_coord {k : ℕ} (i j : Fin k) (v : StdHilbert B) :
    WithCStarModule.equiv Bᵐᵒᵖ _ (finInl i v) j = if j = i then v else 0 :=
  WithCStarModule.equiv_symm_pi_apply _ j

private lemma closedStarIdeal_sum_mem {A : Type*} [CStarAlgebra A]
    (I : ClosedStarIdeal A) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, f i ∈ I) : ∑ i ∈ s, f i ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using I.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact I.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mkFinOp_compact {k : ℕ}
    (M : Mat k (Adjointable B (StdHilbert B) (StdHilbert B)))
    (hM : ∀ i j, M i j ∈ compactClosedStarIdeal B (StdHilbert B)) :
    mkFinOp M ∈ compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) := by
  have heq : mkFinOp M = ∑ i : Fin k, ∑ j : Fin k,
      (finInl i).comp ((M i j).comp (finInl j).adj) :=
    Adjointable.ext fun v => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun r => by
      rw [mkFinOp_apply_coord]
      have hsum_app : ∀ (s : Finset (Fin k))
          (f : Fin k → Adjointable B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
            (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))),
          WithCStarModule.equiv Bᵐᵒᵖ _ ((∑ x ∈ s, f x) v) r =
            ∑ x ∈ s, WithCStarModule.equiv Bᵐᵒᵖ _ (f x v) r := fun s f => by
        rw [adjointable_sum_apply, equiv_pi_sum, Finset.sum_apply]
      have houter : WithCStarModule.equiv Bᵐᵒᵖ _ ((∑ i : Fin k, ∑ j : Fin k,
          (finInl i).comp ((M i j).comp (finInl j).adj)) v) r =
          ∑ i : Fin k, WithCStarModule.equiv Bᵐᵒᵖ _ ((∑ j : Fin k,
            (finInl i).comp ((M i j).comp (finInl j).adj)) v) r :=
        hsum_app Finset.univ (fun i => ∑ j : Fin k, (finInl i).comp ((M i j).comp (finInl j).adj))
      rw [houter]
      refine Eq.trans ?_ (Finset.sum_eq_single r
        (fun i _ hir => by
          rw [hsum_app Finset.univ (fun j => (finInl i).comp ((M i j).comp (finInl j).adj))]
          exact Finset.sum_eq_zero fun j _ => by
            rw [Adjointable.comp_apply, Adjointable.comp_apply, finInl_apply_coord, if_neg hir.symm])
        (fun hr => (hr (Finset.mem_univ r)).elim)).symm
      rw [hsum_app Finset.univ (fun j => (finInl r).comp ((M r j).comp (finInl j).adj))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Adjointable.comp_apply, Adjointable.comp_apply, finInl_apply_coord, if_pos rfl]
      rfl)
  rw [heq]
  exact closedStarIdeal_sum_mem _ _ _ fun i _ =>
    closedStarIdeal_sum_mem _ _ _ fun j _ => comp_compact_comp_r _ _ (hM i j)

private lemma mkFinOp_mul {k : ℕ}
    (M N : Mat k (Adjointable B (StdHilbert B) (StdHilbert B))) :
    mkFinOp (M * N) = (mkFinOp M).comp (mkFinOp N) :=
  Adjointable.ext fun v => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
    let f : Fin k → StdHilbert B := WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v
    rw [mkFinOp_apply_coord, Adjointable.comp_apply, mkFinOp_apply_coord]
    calc ∑ j : Fin k, (M * N) i j (f j)
        = ∑ j : Fin k, ∑ r : Fin k, M i r (N r j (f j)) :=
          Finset.sum_congr rfl fun j _ => by
            rw [Matrix.mul_apply, adjointable_sum_apply]; rfl
      _ = ∑ r : Fin k, ∑ j : Fin k, M i r (N r j (f j)) := Finset.sum_comm
      _ = ∑ r : Fin k, M i r (∑ j : Fin k, N r j (f j)) :=
          Finset.sum_congr rfl fun r _ => (adjointable_map_sum (M i r) Finset.univ _).symm
      _ = ∑ r : Fin k, M i r (WithCStarModule.equiv Bᵐᵒᵖ _ (mkFinOp N v) r) :=
          Finset.sum_congr rfl fun r _ => congrArg (M i r) (mkFinOp_apply_coord N v r).symm)

private lemma mkFinOp_one {k : ℕ} :
    mkFinOp (1 : Mat k (Adjointable B (StdHilbert B) (StdHilbert B))) =
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) :=
  Adjointable.ext fun v => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
    rw [mkFinOp_apply_coord, Adjointable.id_apply, Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq]; rfl
    · intro j _ hji; rw [Matrix.one_apply_ne hji.symm]; rfl
    · intro hi; exact (hi (Finset.mem_univ i)).elim)

private lemma mkFinOp_star {k : ℕ}
    (M : Mat k (Adjointable B (StdHilbert B) (StdHilbert B))) :
    mkFinOp (star M) = (mkFinOp M).adj :=
  Adjointable.ext fun v => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
    rw [mkFinOp_apply_coord]
    change (∑ j : Fin k, (star M i j) (WithCStarModule.equiv Bᵐᵒᵖ _ v j)) =
      ∑ j : Fin k, (M j i).adj (WithCStarModule.equiv Bᵐᵒᵖ _ v j)
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]; rfl)

private lemma mkFinOp_sub {k : ℕ}
    (M N : Mat k (Adjointable B (StdHilbert B) (StdHilbert B))) :
    mkFinOp M - mkFinOp N = mkFinOp (M - N) :=
  Adjointable.ext fun v => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
    rw [Adjointable.sub_apply, equiv_pi_sub, Pi.sub_apply, mkFinOp_apply_coord,
      mkFinOp_apply_coord, mkFinOp_apply_coord, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => rfl)

private lemma countablyGenerated_fin_stdHilbert (m : ℕ) :
    CountablyGenerated B (WithCStarModule Bᵐᵒᵖ (Fin m → StdHilbert B)) := by
  let Hm : Type v := WithCStarModule Bᵐᵒᵖ (Fin m → StdHilbert B)
  by_cases hm0 : m = 0
  · exact ⟨fun _ => (WithCStarModule.equiv Bᵐᵒᵖ _).symm fun i => (hm0 ▸ i).elim0, fun v => by
      have hv : v = 0 := (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => (hm0 ▸ i).elim0)
      rw [hv]; exact subset_closure (Submodule.subset_span ⟨0, 0, (rsmul_zero_right _).symm⟩)⟩
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    obtain ⟨g, hg⟩ := countablyGenerated_stdHilbert (B := B)
    let gen : ℕ → Hm := fun r => finInl ⟨r % m, Nat.mod_lt r hmpos⟩ (g (r / m))
    refine ⟨gen, fun v => ?_⟩
    let Sub := Submodule.span ℂ { y : Hm | ∃ (r : ℕ) (b : B), y = rsmul (gen r) b }
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hc : ∀ i : Fin m, ∃ s ∈ Submodule.span ℂ { y : StdHilbert B | ∃ r b, y = rsmul (g r) b },
        ‖WithCStarModule.equiv Bᵐᵒᵖ _ v i - s‖ < ε / (m : ℝ) := fun i => by
      obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.mp (hg (WithCStarModule.equiv Bᵐᵒᵖ _ v i))
        (ε / (m : ℝ)) (by positivity)
      exact ⟨s, hs, by simpa [dist_eq_norm] using hd⟩
    choose s hs hsd using hc
    have hlift : ∀ i : Fin m, finInl i (s i) ∈ Sub := fun i => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (hs i)
      · rintro _ ⟨r, b, rfl⟩
        refine Submodule.subset_span ⟨m * r + i.val, b, ?_⟩
        have hmod : (m * r + i.val) % m = i.val := by
          simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt i.isLt]
        have hdiv : (m * r + i.val) / m = r := by
          rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt i.isLt, add_zero]
        dsimp only [gen]
        rw [show (⟨(m * r + i.val) % m, _⟩ : Fin m) = i from Fin.ext hmod, hdiv,
          (finInl (B := B) i).map_rsmul]
      · rw [(finInl (B := B) i).map_zero]; exact Sub.zero_mem
      · rintro a b _ _ ha hb; rw [(finInl (B := B) i).map_add]; exact Sub.add_mem ha hb
      · rintro c a _ ha; rw [(finInl (B := B) i).map_smul]; exact Sub.smul_mem c ha
    have hfin_norm : ∀ (i : Fin m) (x : StdHilbert B), ‖finInl (B := B) i x‖ = ‖x‖ := fun i x => by
      have h1 : ‖finInl (B := B) i x‖ = √‖innerR B (finInl (B := B) i x) (finInl (B := B) i x)‖ :=
        norm_eq_sqrt_norm_innerR_self (B := B) (E := Hm) (finInl (B := B) i x)
      have h2 : ‖x‖ = √‖innerR B x x‖ :=
        norm_eq_sqrt_norm_innerR_self (B := B) (E := StdHilbert B) x
      rw [h1, h2]
      refine congrArg Real.sqrt (congrArg norm ?_)
      simp only [innerR, WithCStarModule.pi_inner, Finset.unop_sum]
      rw [Finset.sum_eq_single i]
      · have h := finInl_apply_coord (B := B) i i x; rw [if_pos rfl] at h
        change MulOpposite.unop (inner Bᵐᵒᵖ (WithCStarModule.equiv Bᵐᵒᵖ _ (finInl i x) i)
          (WithCStarModule.equiv Bᵐᵒᵖ _ (finInl i x) i)) = _
        rw [h]
      · intro j _ hji
        have h := finInl_apply_coord (B := B) i j x; rw [if_neg hji] at h
        change MulOpposite.unop (inner Bᵐᵒᵖ (WithCStarModule.equiv Bᵐᵒᵖ _ (finInl i x) j)
          (WithCStarModule.equiv Bᵐᵒᵖ _ (finInl i x) j)) = 0
        rw [h]; simp
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    refine ⟨∑ i : Fin m, finInl i (s i), Sub.sum_mem fun i _ => hlift i, ?_⟩
    rw [dist_eq_norm]
    have hv_eq : v = ∑ i : Fin m, finInl i (WithCStarModule.equiv Bᵐᵒᵖ _ v i) :=
      (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun j => by
        rw [equiv_pi_sum, Finset.sum_apply, Finset.sum_eq_single j]
        · rw [finInl_apply_coord, if_pos rfl]
        · intro i _ hij; rw [finInl_apply_coord, if_neg hij.symm]
        · intro hj; exact (hj (Finset.mem_univ j)).elim)
    rw [hv_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin m, (finInl i (WithCStarModule.equiv Bᵐᵒᵖ _ v i) - finInl i (s i))‖
        ≤ ∑ i : Fin m, ‖finInl (B := B) i (WithCStarModule.equiv Bᵐᵒᵖ _ v i - s i)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [(finInl (B := B) i).map_sub])
      _ = ∑ i : Fin m, ‖WithCStarModule.equiv Bᵐᵒᵖ _ v i - s i‖ :=
          Finset.sum_congr rfl fun i _ => hfin_norm i _
      _ < ∑ _i : Fin m, ε / (m : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hmpos⟩⟩) fun i _ => hsd i
      _ = ε := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp

private noncomputable def mkFredholmFinPair {k : ℕ}
    (T : Adjointable B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
      (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hLT : T.adj.comp T - Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hRT : T.comp T.adj - Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))) :
    KasparovBimodule ℂ B :=
  let Hk := WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)
  let I_ds := Adjointable.id B (DirectSumMod B Hk Hk)
  let hcg : CountablyGenerated B Hk := countablyGenerated_fin_stdHilbert k
  { carrier := DirectSumMod B Hk Hk
    countablyGenerated := countablyGenerated_directSum B Hk hcg hcg
    grading := diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk)
    grading_adj := by rw [diagOp_adj]; exact Adjointable.ext fun _ => rfl
    grading_sq := by
      rw [diagOp_comp, show (Adjointable.id B Hk).comp (Adjointable.id B Hk) =
          Adjointable.id B Hk from Adjointable.ext fun _ => rfl,
        show (-Adjointable.id B Hk).comp (-Adjointable.id B Hk) =
          Adjointable.id B Hk from Adjointable.ext fun y => by
            rw [Adjointable.comp_apply, Adjointable.neg_apply, Adjointable.neg_apply,
              Adjointable.id_apply, Adjointable.id_apply, neg_neg], diagOp_id]
    leftAct :=
      { toFun := fun c => c • I_ds
        map_smul' := fun c d => by simp [smul_smul]
        map_zero' := by simp
        map_add' := fun c d => by simp [add_smul]
        map_mul' := fun c d => by
          change (c * d) • I_ds = (c • I_ds).comp (d • I_ds)
          rw [adj_smul_comp, adj_comp_smul, smul_smul]
          exact congrArg ((c * d) • ·) (Adjointable.ext fun _ => rfl)
        map_star' := fun c => by
          change star c • I_ds = (c • I_ds).adj
          rw [Adjointable.adj_smul, Adjointable.adj_id] }
    leftAct_even := fun c => Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
      (by change (WithCStarModule.equiv Bᵐᵒᵖ _ ((c • I_ds) (diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk) p))).1 =
            (WithCStarModule.equiv Bᵐᵒᵖ _ (diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk) ((c • I_ds) p))).1
          rw [diagOp_fst, Adjointable.id_apply]
          change c • (WithCStarModule.equiv Bᵐᵒᵖ _ (diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk) p)).1 =
            c • (WithCStarModule.equiv Bᵐᵒᵖ _ p).1
          rw [diagOp_fst, Adjointable.id_apply])
      (by change (WithCStarModule.equiv Bᵐᵒᵖ _ ((c • I_ds) (diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk) p))).2 =
            (WithCStarModule.equiv Bᵐᵒᵖ _ (diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk) ((c • I_ds) p))).2
          rw [diagOp_snd, Adjointable.neg_apply, Adjointable.id_apply]
          change c • (WithCStarModule.equiv Bᵐᵒᵖ _ (diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk) p)).2 =
            -(c • (WithCStarModule.equiv Bᵐᵒᵖ _ p).2)
          rw [diagOp_snd, Adjointable.neg_apply, Adjointable.id_apply, smul_neg]))
    op := blockOp2 0 T.adj T 0
    op_odd := Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk)).injective (Prod.ext
      (by change (blockOp2 0 T.adj T 0 ((diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk)).toFun p)).1 =
            -((diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk) (blockOp2 0 T.adj T 0 p)).1)
          rw [blockOp2_fst_val, diagOp_snd_val, Adjointable.neg_apply, Adjointable.id_apply,
            Adjointable.zero_apply, zero_add, T.adj.map_neg, diagOp_fst_val, Adjointable.id_apply,
            blockOp2_fst_val, Adjointable.zero_apply, zero_add])
      (by change (blockOp2 0 T.adj T 0 ((diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk)).toFun p)).2 =
            -((diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk) (blockOp2 0 T.adj T 0 p)).2)
          rw [blockOp2_snd_val, diagOp_fst_val, Adjointable.id_apply, Adjointable.zero_apply, add_zero,
            diagOp_snd_val, Adjointable.neg_apply, Adjointable.id_apply,
            blockOp2_snd_val, Adjointable.zero_apply, add_zero]
          exact (neg_neg _).symm))
    selfAdj_compact := fun c => by
      change (c • I_ds).comp (blockOp2 0 T.adj T 0 - (blockOp2 0 T.adj T 0).adj) ∈ _
      have h : (blockOp2 0 T.adj T 0).adj = blockOp2 0 T.adj T 0 :=
        Adjointable.ext fun p => directSum_ext
          (by change ((blockOp2 0 T.adj T 0).adjointFun p).1 = _; simp [blockOp2, blockOp2_fst_val])
          (by change ((blockOp2 0 T.adj T 0).adjointFun p).2 = _; simp [blockOp2, blockOp2_snd_val])
      rw [h, sub_self, show (c • I_ds).comp 0 = 0 from Adjointable.ext fun _ => by simp]
      exact (compactClosedStarIdeal _ _).zero_mem
    sq_sub_one_compact := fun c => by
      change (c • I_ds).comp ((blockOp2 0 T.adj T 0).comp (blockOp2 0 T.adj T 0) - I_ds) ∈ _
      have h : (blockOp2 0 T.adj T 0).comp (blockOp2 0 T.adj T 0) - I_ds =
          diagOp (T.adj.comp T - Adjointable.id B Hk) (T.comp T.adj - Adjointable.id B Hk) :=
        Adjointable.ext fun p => directSum_ext
          (by simp [blockOp2_fst_val, blockOp2_snd_val, diagOp_fst_val, I_ds])
          (by simp [blockOp2_fst_val, blockOp2_snd_val, diagOp_snd_val, I_ds])
      rw [h, adj_smul_comp, show I_ds.comp (diagOp (T.adj.comp T - Adjointable.id B Hk) (T.comp T.adj - Adjointable.id B Hk)) =
        diagOp (T.adj.comp T - Adjointable.id B Hk) (T.comp T.adj - Adjointable.id B Hk) from Adjointable.ext fun _ => rfl]
      exact (compactClosedStarIdeal _ _).smul_mem c (diagOp_mem_compact hLT hRT)
    comm_compact := fun c => by
      change (blockOp2 0 T.adj T 0).comp (c • I_ds) - (c • I_ds).comp (blockOp2 0 T.adj T 0) ∈ _
      have h : (blockOp2 0 T.adj T 0).comp (c • I_ds) - (c • I_ds).comp (blockOp2 0 T.adj T 0) = 0 :=
        Adjointable.ext fun p => by simp [adj_comp_smul, adj_smul_comp, I_ds]
      rw [h]; exact (compactClosedStarIdeal _ _).zero_mem }

private noncomputable def swapKasparovMod (M : Type v)
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Bᵐᵒᵖ M] [CStarModule Bᵐᵒᵖ M]
    [CompleteSpace M] (hM : CountablyGenerated B M) : KasparovBimodule ℂ B :=
  let I_ds := Adjointable.id B (DirectSumMod B M M)
  { carrier := DirectSumMod B M M
    countablyGenerated := countablyGenerated_directSum B M hM hM
    grading := diagOp (Adjointable.id B M) (-Adjointable.id B M)
    grading_adj := by rw [diagOp_adj]; exact Adjointable.ext fun _ => rfl
    grading_sq := by
      rw [diagOp_comp, show (Adjointable.id B M).comp (Adjointable.id B M) =
          Adjointable.id B M from Adjointable.ext fun _ => rfl,
        show (-Adjointable.id B M).comp (-Adjointable.id B M) =
          Adjointable.id B M from Adjointable.ext fun y => by simp, diagOp_id]
    leftAct :=
      { toFun := fun c => c • I_ds
        map_smul' := fun c d => by simp [smul_smul]
        map_zero' := by simp
        map_add' := fun c d => by simp [add_smul]
        map_mul' := fun c d => by
          change (c * d) • I_ds = (c • I_ds).comp (d • I_ds)
          rw [adj_smul_comp, adj_comp_smul, smul_smul]
          exact congrArg ((c * d) • ·) (Adjointable.ext fun _ => rfl)
        map_star' := fun c => by
          change star c • I_ds = (c • I_ds).adj
          rw [Adjointable.adj_smul, Adjointable.adj_id] }
    leftAct_even := fun c => Adjointable.ext fun p => directSum_ext
      (by simp [diagOp_fst_val, I_ds])
      (by simp [diagOp_snd_val, I_ds])
    op := swapOp (B := B) (E := M)
    op_odd := Adjointable.ext fun p => directSum_ext
      (by simp [swapOp, diagOp_fst_val, diagOp_snd_val])
      (by simp [swapOp, diagOp_fst_val, diagOp_snd_val])
    selfAdj_compact := fun c => by
      change (c • I_ds).comp (swapOp - swapOp.adj) ∈ _
      rw [show (c • I_ds).comp (swapOp - swapOp.adj) = 0 from by
        rw [swapOp_adj]; exact Adjointable.ext fun _ => by simp [Adjointable.sub_apply]]
      exact (compactClosedStarIdeal _ _).zero_mem
    sq_sub_one_compact := fun c => by
      change (c • I_ds).comp (swapOp.comp swapOp - I_ds) ∈ _
      rw [show (c • I_ds).comp (swapOp.comp swapOp - I_ds) = 0 from by
        rw [swapOp_comp_self]; exact Adjointable.ext fun _ => by simp [Adjointable.sub_apply, I_ds]]
      exact (compactClosedStarIdeal _ _).zero_mem
    comm_compact := fun c => by
      change swapOp.comp (c • I_ds) - (c • I_ds).comp swapOp ∈ _
      have : swapOp.comp (c • I_ds) - (c • I_ds).comp swapOp = 0 :=
        Adjointable.ext fun p => by simp [adj_comp_smul, adj_smul_comp, I_ds]
      rw [this]; exact (compactClosedStarIdeal _ _).zero_mem }

private lemma swapKasparovMod_isDegenerate (M : Type v)
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Bᵐᵒᵖ M] [CStarModule Bᵐᵒᵖ M]
    [CompleteSpace M] (hM : CountablyGenerated B M) :
    (swapKasparovMod M hM).IsDegenerate := fun c =>
  let I_ds := Adjointable.id B (DirectSumMod B M M)
  ⟨by change (c • I_ds).comp (swapOp - swapOp.adj) = 0
      rw [swapOp_adj]
      exact Adjointable.ext fun p => by
        let q : DirectSumMod B M M := p
        change (c • I_ds) (swapOp q - swapOp q) = 0
        rw [sub_self]
        exact (c • I_ds).map_zero,
   by change (c • I_ds).comp (swapOp.comp swapOp - I_ds) = 0
      rw [swapOp_comp_self]
      exact Adjointable.ext fun p => by
        let q : DirectSumMod B M M := p
        change (c • I_ds) (q - q) = 0
        rw [sub_self]
        exact (c • I_ds).map_zero,
   by change swapOp.comp (c • I_ds) - (c • I_ds).comp swapOp = 0
      exact Adjointable.ext fun _ => by simp [adj_comp_smul, adj_smul_comp, I_ds]⟩

private def splitHkEquiv {k : ℕ} (hk_pos : 0 < k) :
    AdjointableEquiv B
      (DirectSumMod B (StdHilbert B) (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)))
      (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) :=
  { toAdjointable :=
      { toFun := fun p =>
          let ab := WithCStarModule.equiv Bᵐᵒᵖ _ p
          (WithCStarModule.equiv Bᵐᵒᵖ _).symm fun i =>
            if hi : i.val = 0 then ab.1 else WithCStarModule.equiv Bᵐᵒᵖ _ ab.2 ⟨i.val - 1, by omega⟩
        adjointFun := fun v =>
          let f := WithCStarModule.equiv Bᵐᵒᵖ _ v
          (WithCStarModule.equiv Bᵐᵒᵖ _).symm
            (f ⟨0, hk_pos⟩,
             (WithCStarModule.equiv Bᵐᵒᵖ _).symm fun j => f ⟨j.val + 1, by omega⟩)
        inner_map_left := fun p v => by
          let a := WithCStarModule.equiv Bᵐᵒᵖ _ p
          let f := WithCStarModule.equiv Bᵐᵒᵖ _ v
          simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.prod_inner,
            MulOpposite.unop_add]
          change MulOpposite.unop (∑ i : Fin k, _) = _
          rw [Finset.unop_sum, Finset.unop_sum,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk_pos⟩ : Fin k))]
          refine congrArg₂ (· + ·) ?_ ?_
          · change MulOpposite.unop (inner Bᵐᵒᵖ (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
              ((WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)).symm _) ⟨0, hk_pos⟩) _) = _
            rw [Equiv.apply_symm_apply]
            rfl
          · refine Finset.sum_bij (s := Finset.univ.erase (⟨0, hk_pos⟩ : Fin k))
              (t := (Finset.univ : Finset (Fin (k - 1))))
              (fun i hi => (⟨i.val - 1, by
                have hne : i ≠ ⟨0, hk_pos⟩ := (Finset.mem_erase.mp hi).1
                have : i.val ≠ 0 := fun h => hne (Fin.ext h)
                omega⟩ : Fin (k - 1))) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro i₁ hi₁ i₂ hi₂ heq
              have h1 : i₁.val ≠ 0 := fun h => (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
              have h2 : i₂.val ≠ 0 := fun h => (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
              have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
            · intro j _
              refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩, Fin.ext (by simp)⟩
            · intro i hi
              have h1 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have heq_i : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (show i.val - 1 + 1 = i.val by omega)
              simp [h1, heq_i] }
    adj_comp_self := Adjointable.ext fun p =>
      directSum_ext
        (by change WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
              ((WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)).symm _) ⟨0, hk_pos⟩ = p.1
            rw [Equiv.apply_symm_apply]; simp)
        ((WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)).injective (funext fun j => by
            change WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)
              ((WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)).symm fun j' =>
                WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
                  ((WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)).symm _) ⟨j'.val + 1, by omega⟩) j = _
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; simp))
    self_comp_adj := Adjointable.ext fun v =>
      (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
        change WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
          ((WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)).symm _) i = _
        rw [Equiv.apply_symm_apply]
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, hk_pos⟩ := Fin.ext hi
          subst hi0; simp
        · simp only [hi, ↓reduceDIte]
          change WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)
            ((WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)).symm _) ⟨i.val - 1, by omega⟩ = _
          rw [Equiv.apply_symm_apply]
          exact congrArg (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v)
            (Fin.ext (show i.val - 1 + 1 = i.val by omega))) }

private lemma directSum_grading_eq (E₁ E₂ : KasparovBimodule ℂ B) :
    (E₁.directSum E₂).grading = diagOp E₁.grading E₂.grading := rfl

private lemma directSum_leftAct_eq (E₁ E₂ : KasparovBimodule ℂ B) (c : ℂ) :
    (E₁.directSum E₂).leftAct c = diagOp (E₁.leftAct c) (E₂.leftAct c) := rfl

private lemma directSum_op_eq (E₁ E₂ : KasparovBimodule ℂ B) :
    (E₁.directSum E₂).op = diagOp E₁.op E₂.op := rfl

private lemma vshuffle_grad_comm {k : ℕ} (hk_pos : 0 < k)
    (E : KasparovBimodule ℂ B)
    (U₀ : AdjointableEquiv B (DirectSumMod B (evenMod E) (StdHilbert B)) (StdHilbert B))
    (U₁ : AdjointableEquiv B (DirectSumMod B (oddMod E) (StdHilbert B)) (StdHilbert B))
    (Vshuffle : AdjointableEquiv B
      (DirectSumMod B
        (DirectSumMod B (DirectSumMod B (evenMod E) (oddMod E))
          (DirectSumMod B (StdHilbert B) (StdHilbert B)))
        (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))))
      (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
        (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))))
    (hV_coord1 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).1 i =
      if hi : i.val = 0 then U₀ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.1, p.1.2.1))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.1 ⟨i.val - 1, by omega⟩)
    (hV_coord2 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).2 i =
      if hi : i.val = 0 then U₁ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.2, p.1.2.2))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.2 ⟨i.val - 1, by omega⟩) :
    let Hk := WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)
    let Mcore := DirectSumMod B (evenMod E) (oddMod E)
    let M1 := DirectSumMod B (StdHilbert B) (StdHilbert B)
    let Mtail := WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)
    let Mrest := DirectSumMod B Mtail Mtail
    let Msrc := DirectSumMod B (DirectSumMod B Mcore M1) Mrest
    let gCore : Adjointable B Mcore Mcore := diagOp (Adjointable.id B (evenMod E)) (-Adjointable.id B (oddMod E))
    let g1 : Adjointable B M1 M1 := diagOp (Adjointable.id B (StdHilbert B)) (-Adjointable.id B (StdHilbert B))
    let gRest : Adjointable B Mrest Mrest := diagOp (Adjointable.id B Mtail) (-Adjointable.id B Mtail)
    let gSrc : Adjointable B Msrc Msrc := diagOp (diagOp gCore g1) gRest
    let gDst : Adjointable B (DirectSumMod B Hk Hk) (DirectSumMod B Hk Hk) :=
      diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk)
    Vshuffle.toAdjointable.comp gSrc = gDst.comp Vshuffle.toAdjointable := by
  intro Hk Mcore M1 Mtail Mrest Msrc gCore g1 gRest gSrc gDst
  refine Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
    ((WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
      rw [Adjointable.comp_apply, Adjointable.comp_apply, hV_coord1]
      change _ = WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) ((diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk)).toFun (Vshuffle p))).1 i
      rw [diagOp_fst_toFun]
      change _ = WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) (Vshuffle p)).1 i
      rw [hV_coord1]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte]
        exact congrArg U₀.toAdjointable (directSum_ext
          (by rw [directSum_symm_fst, directSum_symm_fst]
              change ((diagOp (diagOp gCore g1) gRest).toFun p).1.1.1 = p.1.1.1
              rw [diagOp_fst_val, diagOp_fst_val, diagOp_fst_val]; rfl)
          (by rw [directSum_symm_snd, directSum_symm_snd]
              change ((diagOp (diagOp gCore g1) gRest).toFun p).1.2.1 = p.1.2.1
              rw [diagOp_fst_val, diagOp_snd_val, diagOp_fst_val]; rfl))
      · simp only [hi, ↓reduceDIte]
        change WithCStarModule.equiv Bᵐᵒᵖ _ ((diagOp (diagOp gCore g1) gRest).toFun p).2.1 _ = _
        rw [diagOp_snd_val, diagOp_fst_val]; rfl))
    ((WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
      rw [Adjointable.comp_apply, Adjointable.comp_apply, hV_coord2]
      change _ = WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) ((diagOp (Adjointable.id B Hk) (-Adjointable.id B Hk)).toFun (Vshuffle p))).2 i
      rw [diagOp_snd_toFun]
      change _ = -(WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) (Vshuffle p)).2 i)
      rw [hV_coord2]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte]
        rw [← U₁.toAdjointable.map_neg]
        exact congrArg U₁.toAdjointable (directSum_ext
          (by change ((diagOp (diagOp gCore g1) gRest).toFun p).1.1.2 = -p.1.1.2
              rw [diagOp_fst_val, diagOp_fst_val, diagOp_snd_val]; rfl)
          (by change ((diagOp (diagOp gCore g1) gRest).toFun p).1.2.2 = -p.1.2.2
              rw [diagOp_fst_val, diagOp_snd_val, diagOp_snd_val]; rfl))
      · simp only [hi, ↓reduceDIte]
        change WithCStarModule.equiv Bᵐᵒᵖ _ ((diagOp (diagOp gCore g1) gRest).toFun p).2.2 _ = _
        rw [diagOp_snd_val, diagOp_snd_val]; rfl)))

private lemma vshuffle_op_comm {k : ℕ} (hk_pos : 0 < k)
    (E : KasparovBimodule ℂ B)
    (U₀ : AdjointableEquiv B (DirectSumMod B (evenMod E) (StdHilbert B)) (StdHilbert B))
    (U₁ : AdjointableEquiv B (DirectSumMod B (oddMod E) (StdHilbert B)) (StdHilbert B))
    (Vshuffle : AdjointableEquiv B
      (DirectSumMod B
        (DirectSumMod B (DirectSumMod B (evenMod E) (oddMod E))
          (DirectSumMod B (StdHilbert B) (StdHilbert B)))
        (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))))
      (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
        (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))))
    (hV_coord1 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).1 i =
      if hi : i.val = 0 then U₀ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.1, p.1.2.1))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.1 ⟨i.val - 1, by omega⟩)
    (hV_coord2 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).2 i =
      if hi : i.val = 0 then U₁ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.2, p.1.2.2))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.2 ⟨i.val - 1, by omega⟩)
    (S : Adjointable B (evenMod E) (oddMod E))
    (S' : Adjointable B (StdHilbert B) (StdHilbert B))
    (hS'_def : S' = U₁.toAdjointable.comp
      ((diagOp S (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable))
    (SpadOp : Adjointable B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
      (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_coord : ∀ v (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) (SpadOp v) i =
        if hi : i.val = 0 then S' (WithCStarModule.equiv Bᵐᵒᵖ _ v ⟨0, hk_pos⟩)
        else WithCStarModule.equiv Bᵐᵒᵖ _ v i)
    (hSpad_adj_coord : ∀ v (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) (SpadOp.adj v) i =
        if hi : i.val = 0 then S'.adj (WithCStarModule.equiv Bᵐᵒᵖ _ v ⟨0, hk_pos⟩)
        else WithCStarModule.equiv Bᵐᵒᵖ _ v i) :
    let Hk := WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)
    let Mcore := DirectSumMod B (evenMod E) (oddMod E)
    let M1 := DirectSumMod B (StdHilbert B) (StdHilbert B)
    let Mtail := WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)
    let Mrest := DirectSumMod B Mtail Mtail
    let oCore : Adjointable B Mcore Mcore := blockOp2 0 S.adj S 0
    let o1 : Adjointable B M1 M1 := blockOp2 0 (Adjointable.id B (StdHilbert B)) (Adjointable.id B (StdHilbert B)) 0
    let oRest : Adjointable B Mrest Mrest := blockOp2 0 (Adjointable.id B Mtail) (Adjointable.id B Mtail) 0
    let oSrc : Adjointable B (DirectSumMod B (DirectSumMod B Mcore M1) Mrest)
        (DirectSumMod B (DirectSumMod B Mcore M1) Mrest) := diagOp (diagOp oCore o1) oRest
    let oDst : Adjointable B (DirectSumMod B Hk Hk) (DirectSumMod B Hk Hk) := blockOp2 0 SpadOp.adj SpadOp 0
    Vshuffle.toAdjointable.comp oSrc = oDst.comp Vshuffle.toAdjointable := by
  intro Hk Mcore M1 Mtail Mrest oCore o1 oRest oSrc oDst
  have hS'_adj : S'.adj = U₀.toAdjointable.comp
      ((diagOp S.adj (Adjointable.id B (StdHilbert B))).comp U₁.symm.toAdjointable) := by
    rw [hS'_def, Adjointable.adj_comp, Adjointable.adj_comp,
      show (diagOp S (Adjointable.id B (StdHilbert B))).adj =
        diagOp S.adj (Adjointable.id B (StdHilbert B)) from
        Adjointable.ext fun q => directSum_ext
          (by change ((diagOp S (Adjointable.id B (StdHilbert B))).adjointFun q).1 = _
              simp [diagOp, blockOp])
          (by change ((diagOp S (Adjointable.id B (StdHilbert B))).adjointFun q).2 = _
              simp [diagOp, blockOp])]
    exact Adjointable.ext fun _ => rfl
  refine Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
    ((WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
      rw [Adjointable.comp_apply, Adjointable.comp_apply, hV_coord1]
      change _ = WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        ((blockOp2 0 SpadOp.adj SpadOp 0).toFun (Vshuffle p)).1 i
      rw [blockOp2_fst_val, Adjointable.zero_apply, zero_add, hSpad_adj_coord]
      change _ = if hi : i.val = 0 then
          S'.adj (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
            (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) (Vshuffle p)).2 ⟨0, hk_pos⟩)
        else
          WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
            (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) (Vshuffle p)).2 i
      rw [hV_coord2]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte]
        rw [hS'_adj, Adjointable.comp_apply, Adjointable.comp_apply, U₁.left_inv]
        refine congrArg U₀.toAdjointable (directSum_ext ?_ ?_)
        · rw [directSum_symm_fst, diagOp_fst_val]
          simp [oSrc, oCore, diagOp_fst_val, blockOp2_fst_val]
        · rw [directSum_symm_snd, diagOp_snd_val]
          simp [oSrc, o1, diagOp_fst_val, diagOp_snd_val, blockOp2_fst_val]
      · simp only [hi, ↓reduceDIte]
        have hv2 := hV_coord2 p i
        simp only [hi, ↓reduceDIte] at hv2
        simp only [oSrc, diagOp_snd_val, oRest, blockOp2_fst_val, Adjointable.zero_apply,
          zero_add, Adjointable.id_apply]
        exact hv2.symm))
    ((WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
      rw [Adjointable.comp_apply, Adjointable.comp_apply, hV_coord2]
      change _ = WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        ((blockOp2 0 SpadOp.adj SpadOp 0).toFun (Vshuffle p)).2 i
      rw [blockOp2_snd_val, Adjointable.zero_apply, add_zero, hSpad_coord]
      change _ = if hi : i.val = 0 then
          S' (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
            (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) (Vshuffle p)).1 ⟨0, hk_pos⟩)
        else
          WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
            (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) (Vshuffle p)).1 i
      rw [hV_coord1]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte]
        rw [hS'_def, Adjointable.comp_apply, Adjointable.comp_apply, U₀.left_inv]
        refine congrArg U₁.toAdjointable (directSum_ext ?_ ?_)
        · rw [directSum_symm_fst, diagOp_fst_val]
          simp [oSrc, oCore, diagOp_fst_val, blockOp2_snd_val]
        · rw [directSum_symm_snd, diagOp_snd_val]
          simp [oSrc, o1, diagOp_fst_val, diagOp_snd_val, blockOp2_snd_val]
      · simp only [hi, ↓reduceDIte]
        have hv1 := hV_coord1 p i
        simp only [hi, ↓reduceDIte] at hv1
        simp only [oSrc, diagOp_snd_val, oRest, blockOp2_snd_val, Adjointable.zero_apply,
          add_zero, Adjointable.id_apply]
        exact hv1.symm)))

private lemma mkFinOp_pad0_adj_coord {k : ℕ} (hk : 0 < k)
    (T : Adjointable B (StdHilbert B) (StdHilbert B))
    (v : WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) (i : Fin k) :
    let P : Mat k (Adjointable B (StdHilbert B) (StdHilbert B)) := fun a b =>
      if a.val = 0 ∧ b.val = 0 then T else if a = b then 1 else 0
    WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) ((mkFinOp P).adj v) i =
      if i.val = 0 then T.adj (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v ⟨0, hk⟩)
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v i := by
  intro P
  rw [← mkFinOp_star, mkFinOp_apply_coord, Finset.sum_eq_single i]
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi; subst hi0; simp [P]
    · simp [P, hi]
  · intro j _ hji
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact (hji (Fin.ext (by omega))).elim
    · simp only [P, hi, hj, hji, false_and, ↓reduceIte]; rfl
    · simp only [P, hi, hji, and_false, ↓reduceIte]; rfl
    · simp only [P, hi, hji, and_false, ↓reduceIte]; rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mkFinOp_pad0_left {k : ℕ} (hk : 0 < k)
    (T : Adjointable B (StdHilbert B) (StdHilbert B)) :
    let P : Mat k (Adjointable B (StdHilbert B) (StdHilbert B)) := fun i j =>
      if i.val = 0 ∧ j.val = 0 then T else if i = j then 1 else 0
    (mkFinOp P).adj.comp (mkFinOp P) -
        Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) =
      (finInl ⟨0, hk⟩).comp ((T.adj.comp T - Adjointable.id B (StdHilbert B)).comp
        (finInl ⟨0, hk⟩).adj) := by
  intro P
  have hmat : ∀ i j : Fin k, (star P * P) i j =
      if i = ⟨0, hk⟩ ∧ j = ⟨0, hk⟩ then T.adj.comp T else if i = j then 1 else 0 := fun i j => by
    have hmul : (star P * P) i j = ∑ r : Fin k, star (P r i) * P r j := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun r _ => by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    rw [hmul]
    by_cases hi : i = ⟨0, hk⟩ <;> by_cases hj : j = ⟨0, hk⟩
    · subst hi; subst hj
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single ⟨0, hk⟩]
      · simp [P]; rfl
      · intro r _ hr
        have hrv : r.val ≠ 0 := fun h => hr (Fin.ext h)
        simp [P, hrv, hr, star_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · subst hi
      have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [if_neg (by simp [hj]), if_neg (Ne.symm hj)]
      exact Finset.sum_eq_zero fun r _ => by
        by_cases hr : r = ⟨0, hk⟩
        · subst hr; simp [P, hjv, Ne.symm hj, mul_zero]
        · have hrv : r.val ≠ 0 := fun h => hr (Fin.ext h); simp [P, hrv, hr, star_zero, zero_mul]
    · subst hj
      have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [if_neg (by simp [hi]), if_neg hi]
      exact Finset.sum_eq_zero fun r _ => by
        by_cases hr : r = ⟨0, hk⟩
        · subst hr; simp [P, hiv, Ne.symm hi, star_zero, zero_mul]
        · have hrv : r.val ≠ 0 := fun h => hr (Fin.ext h); simp [P, hrv, hr, mul_zero]
    · have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [if_neg (by simp [hi])]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, Finset.sum_eq_single i]
        · simp [P, hiv, star_one, one_mul]
        · intro r _ hr; simp [P, hiv, hr, star_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hij]
        exact Finset.sum_eq_zero fun r _ => by
          by_cases hr : r = i
          · subst hr; simp [P, hiv, hij, mul_zero]
          · simp [P, hiv, hr, star_zero, zero_mul]
  exact Adjointable.ext fun v => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
    rw [Adjointable.sub_apply, equiv_pi_sub, Pi.sub_apply, Adjointable.id_apply,
      ← mkFinOp_star, ← mkFinOp_mul, mkFinOp_apply_coord,
      Adjointable.comp_apply, Adjointable.comp_apply, finInl_apply_coord]
    have hsum : ∑ j : Fin k, (star P * P) i j (WithCStarModule.equiv Bᵐᵒᵖ _ v j) =
        (if i = ⟨0, hk⟩ then T.adj.comp T (WithCStarModule.equiv Bᵐᵒᵖ _ v ⟨0, hk⟩)
          else WithCStarModule.equiv Bᵐᵒᵖ _ v i) := by
      rw [Finset.sum_eq_single i]
      · rw [hmat i i]; by_cases hi : i = ⟨0, hk⟩
        · subst hi; simp
        · simp [hi]
      · intro j _ hji; rw [hmat i j]
        by_cases hi : i = ⟨0, hk⟩
        · subst hi; simp [hji, hji.symm]
        · simp [hi, hji, hji.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    by_cases hi : i = ⟨0, hk⟩
    · subst hi; simp [Adjointable.sub_apply]; rfl
    · simp [hi])

private lemma mkFinOp_pad0_right {k : ℕ} (hk : 0 < k)
    (T : Adjointable B (StdHilbert B) (StdHilbert B)) :
    let P : Mat k (Adjointable B (StdHilbert B) (StdHilbert B)) := fun i j =>
      if i.val = 0 ∧ j.val = 0 then T else if i = j then 1 else 0
    (mkFinOp P).comp (mkFinOp P).adj -
        Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) =
      (finInl ⟨0, hk⟩).comp ((T.comp T.adj - Adjointable.id B (StdHilbert B)).comp
        (finInl ⟨0, hk⟩).adj) := by
  intro P
  have hmat : ∀ i j : Fin k, (P * star P) i j =
      if i = ⟨0, hk⟩ ∧ j = ⟨0, hk⟩ then T.comp T.adj else if i = j then 1 else 0 := fun i j => by
    have hmul : (P * star P) i j = ∑ r : Fin k, P i r * star (P j r) := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun r _ => by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    rw [hmul]
    by_cases hi : i = ⟨0, hk⟩ <;> by_cases hj : j = ⟨0, hk⟩
    · subst hi; subst hj
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single ⟨0, hk⟩]
      · simp [P]; rfl
      · intro r _ hr
        have hrv : r.val ≠ 0 := fun h => hr (Fin.ext h)
        simp [P, hrv, Ne.symm hr, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · subst hi
      have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [if_neg (by simp [hj]), if_neg (Ne.symm hj)]
      exact Finset.sum_eq_zero fun r _ => by
        by_cases hr : r = ⟨0, hk⟩
        · subst hr; simp [P, hjv, hj, Ne.symm hj, star_zero, mul_zero]
        · have hrv : r.val ≠ 0 := fun h => hr (Fin.ext h); simp [P, hrv, Ne.symm hr, zero_mul]
    · subst hj
      have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [if_neg (by simp [hi]), if_neg hi]
      exact Finset.sum_eq_zero fun r _ => by
        by_cases hr : r = ⟨0, hk⟩
        · subst hr; simp [P, hiv, hi, zero_mul]
        · have hrv : r.val ≠ 0 := fun h => hr (Fin.ext h); simp [P, hrv, Ne.symm hr, star_zero, mul_zero]
    · have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [if_neg (by simp [hi])]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, Finset.sum_eq_single i]
        · simp [P, hiv, star_one, mul_one]
        · intro r _ hr; simp [P, hiv, Ne.symm hr, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hij]
        exact Finset.sum_eq_zero fun r _ => by
          by_cases hr : r = i
          · subst hr; simp [P, hiv, hij, Ne.symm hij, star_zero, mul_zero]
          · simp [P, hiv, Ne.symm hr, zero_mul]
  exact Adjointable.ext fun v => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (funext fun i => by
    rw [Adjointable.sub_apply, equiv_pi_sub, Pi.sub_apply, Adjointable.id_apply,
      ← mkFinOp_star, ← mkFinOp_mul, mkFinOp_apply_coord,
      Adjointable.comp_apply, Adjointable.comp_apply, finInl_apply_coord]
    have hsum : ∑ j : Fin k, (P * star P) i j (WithCStarModule.equiv Bᵐᵒᵖ _ v j) =
        (if i = ⟨0, hk⟩ then T.comp T.adj (WithCStarModule.equiv Bᵐᵒᵖ _ v ⟨0, hk⟩)
          else WithCStarModule.equiv Bᵐᵒᵖ _ v i) := by
      rw [Finset.sum_eq_single i]
      · rw [hmat i i]; by_cases hi : i = ⟨0, hk⟩
        · subst hi; simp
        · simp [hi]
      · intro j _ hji; rw [hmat i j]
        by_cases hi : i = ⟨0, hk⟩
        · subst hi; simp [hji, hji.symm]
        · simp [hi, hji, hji.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    by_cases hi : i = ⟨0, hk⟩
    · subst hi; simp [Adjointable.sub_apply]; rfl
    · simp [hi])

private lemma diagOp_smul_id {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂] (c : ℂ) :
    diagOp (c • Adjointable.id B E₁) (c • Adjointable.id B E₂) =
      c • Adjointable.id B (DirectSumMod B E₁ E₂) :=
  Adjointable.ext fun p => directSum_ext
    (by rw [diagOp_fst_val]; rfl) (by rw [diagOp_snd_val]; rfl)

private lemma blockOp2_anti_diagOp {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
    (S : Adjointable B E₁ E₂) :
    (blockOp2 0 S.adj S 0).comp (diagOp (Adjointable.id B E₁) (-Adjointable.id B E₂)) =
      -(diagOp (Adjointable.id B E₁) (-Adjointable.id B E₂)).comp (blockOp2 0 S.adj S 0) :=
  Adjointable.ext fun p => directSum_ext
    (by
      change (0 : Adjointable B E₁ E₁) p.1 +
          S.adj ((diagOp (Adjointable.id B E₁) (-Adjointable.id B E₂) p).2) =
        -((diagOp (Adjointable.id B E₁) (-Adjointable.id B E₂) (blockOp2 0 S.adj S 0 p)).1)
      rw [Adjointable.zero_apply, zero_add, diagOp_snd_val, Adjointable.neg_apply,
        Adjointable.id_apply, diagOp_fst_val, Adjointable.id_apply, blockOp2_fst_val,
        Adjointable.zero_apply, zero_add, S.adj.map_neg])
    (by
      change S ((diagOp (Adjointable.id B E₁) (-Adjointable.id B E₂) p).1) +
          (0 : Adjointable B E₂ E₂) p.2 =
        -((diagOp (Adjointable.id B E₁) (-Adjointable.id B E₂) (blockOp2 0 S.adj S 0 p)).2)
      rw [Adjointable.zero_apply, add_zero, diagOp_fst_val, Adjointable.id_apply,
        diagOp_snd_val, Adjointable.neg_apply, Adjointable.id_apply, blockOp2_snd_val,
        Adjointable.zero_apply, add_zero, neg_neg])

private lemma smul_id_comp_mem_compact {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
    (c : ℂ) {K : Adjointable B E E} (hK : K ∈ compactClosedStarIdeal B E) :
    (c • Adjointable.id B E).comp K ∈ compactClosedStarIdeal B E := by
  have heq : (c • Adjointable.id B E).comp K = c • K := Adjointable.ext fun _ => rfl
  rw [heq]; exact (compactClosedStarIdeal B E).smul_mem c hK

private lemma comp_smul_id_mem_compact {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
    (c : ℂ) {K : Adjointable B E E} (hK : K ∈ compactClosedStarIdeal B E) :
    K.comp (c • Adjointable.id B E) ∈ compactClosedStarIdeal B E := by
  have heq : K.comp (c • Adjointable.id B E) = c • K := Adjointable.ext fun p => K.map_smul c p
  rw [heq]; exact (compactClosedStarIdeal B E).smul_mem c hK

private lemma swapOp_eq_blockOp2 {M : Type v}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Bᵐᵒᵖ M] [CStarModule Bᵐᵒᵖ M] :
    swapOp (B := B) (E := M) = blockOp2 0 (Adjointable.id B M) (Adjointable.id B M) 0 :=
  Adjointable.ext fun p => directSum_ext
    (by change p.2 = ((blockOp2 0 (Adjointable.id B M) (Adjointable.id B M) 0).toFun p).1
        rw [blockOp2_fst_val, Adjointable.zero_apply, Adjointable.id_apply, zero_add])
    (by change p.1 = ((blockOp2 0 (Adjointable.id B M) (Adjointable.id B M) 0).toFun p).2
        rw [blockOp2_snd_val, Adjointable.zero_apply, Adjointable.id_apply, add_zero])

private lemma diagOp_triple_smul_id {M₁ M₂ M₃ : Type v}
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁] [SMul Bᵐᵒᵖ M₁] [CStarModule Bᵐᵒᵖ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂] [SMul Bᵐᵒᵖ M₂] [CStarModule Bᵐᵒᵖ M₂]
    [NormedAddCommGroup M₃] [NormedSpace ℂ M₃] [SMul Bᵐᵒᵖ M₃] [CStarModule Bᵐᵒᵖ M₃] (c : ℂ) :
    diagOp (diagOp (c • Adjointable.id B M₁) (c • Adjointable.id B M₂))
      (c • Adjointable.id B M₃) =
      c • Adjointable.id B (DirectSumMod B (DirectSumMod B M₁ M₂) M₃) :=
  (congrArg (fun T => diagOp T (c • Adjointable.id B M₃))
    (diagOp_smul_id (E₁ := M₁) (E₂ := M₂) c)).trans
    (diagOp_smul_id (E₁ := DirectSumMod B M₁ M₂) (E₂ := M₃) c)

private lemma mkFredholmFinPair_eq_zero_of_compact_unitary {k : ℕ}
    (SpadOp Uop : Adjointable B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
      (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_L : SpadOp.adj.comp SpadOp -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_R : SpadOp.comp SpadOp.adj -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hUop_unit : Uop.adj.comp Uop = Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∧
      Uop.comp Uop.adj = Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSU_K : Uop - SpadOp ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))) :
    KK.mk (mkFredholmFinPair SpadOp hSpad_L hSpad_R) = 0 := by
  let Hk := WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)
  have hdiff_K : blockOp2 0 Uop.adj Uop 0 - blockOp2 0 SpadOp.adj SpadOp 0 ∈
      compactClosedStarIdeal B (DirectSumMod B Hk Hk) := by
    let i1 : Adjointable B Hk (DirectSumMod B Hk Hk) := inlOp B Hk Hk
    let i2 : Adjointable B Hk (DirectSumMod B Hk Hk) := inrOp B Hk Hk
    have heq : blockOp2 0 Uop.adj Uop 0 - blockOp2 0 SpadOp.adj SpadOp 0 =
        i1.comp ((Uop - SpadOp).adj.comp i2.adj) + i2.comp ((Uop - SpadOp).comp i1.adj) :=
      Adjointable.ext fun p => directSum_ext (B := B) (E₁ := Hk) (E₂ := Hk)
        (by simp [blockOp2_fst_val, i1, i2, inlOp, inrOp])
        (by simp [blockOp2_snd_val, i1, i2, inlOp, inrOp])
    rw [heq]
    exact (compactClosedStarIdeal B (DirectSumMod B Hk Hk)).add_mem
      (comp_compact_comp_r i1 i2.adj ((compactClosedStarIdeal B Hk).star_mem _ hSU_K))
      (comp_compact_comp_r i2 i1.adj hSU_K)
  have hpert := KasparovBimodule.homotopic_replaceOp_of_compact
    (mkFredholmFinPair SpadOp hSpad_L hSpad_R) (blockOp2 0 Uop.adj Uop 0)
    (blockOp2_anti_diagOp Uop)
    (fun c => by
      have h : ((mkFredholmFinPair SpadOp hSpad_L hSpad_R).leftAct c).comp
          (blockOp2 0 Uop.adj Uop 0 - blockOp2 0 SpadOp.adj SpadOp 0) =
          c • (blockOp2 0 Uop.adj Uop 0 - blockOp2 0 SpadOp.adj SpadOp 0) :=
        Adjointable.ext fun _ => rfl
      exact h ▸ (compactClosedStarIdeal B (DirectSumMod B Hk Hk)).smul_mem c hdiff_K)
    (fun c => by
      have h : (blockOp2 0 Uop.adj Uop 0 - blockOp2 0 SpadOp.adj SpadOp 0).comp
          ((mkFredholmFinPair SpadOp hSpad_L hSpad_R).leftAct c) =
          c • (blockOp2 0 Uop.adj Uop 0 - blockOp2 0 SpadOp.adj SpadOp 0) :=
        Adjointable.ext fun p => (blockOp2 0 Uop.adj Uop 0 - blockOp2 0 SpadOp.adj SpadOp 0).map_smul c p
      exact h ▸ (compactClosedStarIdeal B (DirectSumMod B Hk Hk)).smul_mem c hdiff_K)
  have hU_deg : (mkFredholmFinPair Uop
      (by rw [hUop_unit.1, sub_self]; exact (compactClosedStarIdeal _ _).zero_mem)
      (by rw [hUop_unit.2, sub_self]; exact (compactClosedStarIdeal _ _).zero_mem)).IsDegenerate :=
    fun c =>
      let I_ds := Adjointable.id B (DirectSumMod B Hk Hk)
      ⟨by change (c • I_ds).comp (blockOp2 0 Uop.adj Uop 0 - (blockOp2 0 Uop.adj Uop 0).adj) = 0
          have h : (blockOp2 0 Uop.adj Uop 0).adj = blockOp2 0 Uop.adj Uop 0 :=
            Adjointable.ext fun p => directSum_ext (B := B) (E₁ := Hk) (E₂ := Hk)
              (by change ((blockOp2 0 Uop.adj Uop 0).adjointFun p).1 = _; simp [blockOp2])
              (by change ((blockOp2 0 Uop.adj Uop 0).adjointFun p).2 = _; simp [blockOp2])
          rw [h, sub_self]; exact Adjointable.ext fun _ => by simp,
       by change (c • I_ds).comp ((blockOp2 0 Uop.adj Uop 0).comp (blockOp2 0 Uop.adj Uop 0) - I_ds) = 0
          have h : (blockOp2 0 Uop.adj Uop 0).comp (blockOp2 0 Uop.adj Uop 0) = I_ds :=
            Adjointable.ext fun p => directSum_ext (B := B) (E₁ := Hk) (E₂ := Hk)
              (by simp only [Adjointable.comp_apply, blockOp2_fst_val, blockOp2_snd_val,
                    Adjointable.zero_apply, zero_add, add_zero, I_ds, Adjointable.id_apply]
                  exact congrArg (fun T : Adjointable B Hk Hk => T p.1) hUop_unit.1)
              (by simp only [Adjointable.comp_apply, blockOp2_fst_val, blockOp2_snd_val,
                    Adjointable.zero_apply, zero_add, add_zero, I_ds, Adjointable.id_apply]
                  exact congrArg (fun T : Adjointable B Hk Hk => T p.2) hUop_unit.2)
          rw [h, sub_self]; exact Adjointable.ext fun _ => by simp,
       by change (blockOp2 0 Uop.adj Uop 0).comp (c • I_ds) - (c • I_ds).comp (blockOp2 0 Uop.adj Uop 0) = 0
          exact Adjointable.ext fun _ => by simp [adj_comp_smul, adj_smul_comp, I_ds]⟩
  exact (Quotient.sound hpert).trans (KK.mk_zero_of_isDegenerate hU_deg)

private lemma directSum_leftAct_smul_apply {E₁ E₂ : KasparovBimodule ℂ B} (c : ℂ)
    (h1 : ∀ x : E₁.carrier, E₁.leftAct c x = c • x)
    (h2 : ∀ y : E₂.carrier, E₂.leftAct c y = c • y)
    (p : (E₁.directSum E₂).carrier) :
    (E₁.directSum E₂).leftAct c p = c • p := by
  rw [directSum_leftAct_eq]
  apply (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier)).injective
  exact Prod.ext
    ((diagOp_fst_val (E₁.leftAct c) (E₂.leftAct c) p).trans (h1 _))
    ((diagOp_snd_val (E₁.leftAct c) (E₂.leftAct c) p).trans (h2 _))

private lemma kasparov_finPair_h1 {k : ℕ} (hk_pos : 0 < k)
    (E : KasparovBimodule ℂ B)
    (U₀ : AdjointableEquiv B (DirectSumMod B (evenMod E) (StdHilbert B)) (StdHilbert B))
    (U₁ : AdjointableEquiv B (DirectSumMod B (oddMod E) (StdHilbert B)) (StdHilbert B))
    (Vshuffle : AdjointableEquiv B
      (DirectSumMod B
        (DirectSumMod B (DirectSumMod B (evenMod E) (oddMod E))
          (DirectSumMod B (StdHilbert B) (StdHilbert B)))
        (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))))
      (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
        (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))))
    (hV_coord1 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).1 i =
      if hi : i.val = 0 then U₀ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.1, p.1.2.1))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.1 ⟨i.val - 1, by omega⟩)
    (hV_coord2 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).2 i =
      if hi : i.val = 0 then U₁ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.2, p.1.2.2))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.2 ⟨i.val - 1, by omega⟩)
    (SpadOp : Adjointable B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
      (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_L : SpadOp.adj.comp SpadOp -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_R : SpadOp.comp SpadOp.adj -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))) :
    Vshuffle.toAdjointable.comp
      (((coreBimodule E).directSum (swapKasparovMod (StdHilbert B) countablyGenerated_stdHilbert)).directSum
        (swapKasparovMod (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (countablyGenerated_fin_stdHilbert (k - 1)))).grading =
      (mkFredholmFinPair SpadOp hSpad_L hSpad_R).grading.comp Vshuffle.toAdjointable := by
  let Mcore := DirectSumMod B (evenMod E) (oddMod E)
  let M1 := DirectSumMod B (StdHilbert B) (StdHilbert B)
  let Mtail := WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)
  let Mrest := DirectSumMod B Mtail Mtail
  let Msrc := DirectSumMod B (DirectSumMod B Mcore M1) Mrest
  let gCore : Adjointable B Mcore Mcore := diagOp (Adjointable.id B (evenMod E)) (-Adjointable.id B (oddMod E))
  let g1 : Adjointable B M1 M1 := diagOp (Adjointable.id B (StdHilbert B)) (-Adjointable.id B (StdHilbert B))
  let gRest : Adjointable B Mrest Mrest := diagOp (Adjointable.id B Mtail) (-Adjointable.id B Mtail)
  let gSrc : Adjointable B Msrc Msrc := diagOp (diagOp gCore g1) gRest
  have hsrc_grad :
      (((coreBimodule E).directSum (swapKasparovMod (StdHilbert B) countablyGenerated_stdHilbert)).directSum
        (swapKasparovMod Mtail (countablyGenerated_fin_stdHilbert (k - 1)))).grading = gSrc := by
    rw [directSum_grading_eq, directSum_grading_eq]; rfl
  exact (congrArg (Adjointable.comp Vshuffle.toAdjointable) hsrc_grad).trans
    (vshuffle_grad_comm hk_pos E U₀ U₁ Vshuffle hV_coord1 hV_coord2)

private lemma kasparov_finPair_h2 {k : ℕ}
    (E : KasparovBimodule ℂ B)
    (Vshuffle : AdjointableEquiv B
      (DirectSumMod B
        (DirectSumMod B (DirectSumMod B (evenMod E) (oddMod E))
          (DirectSumMod B (StdHilbert B) (StdHilbert B)))
        (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))))
      (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
        (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))))
    (SpadOp : Adjointable B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
      (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_L : SpadOp.adj.comp SpadOp -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_R : SpadOp.comp SpadOp.adj -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))) (c : ℂ) :
    Vshuffle.toAdjointable.comp
      ((((coreBimodule E).directSum (swapKasparovMod (StdHilbert B) countablyGenerated_stdHilbert)).directSum
        (swapKasparovMod (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (countablyGenerated_fin_stdHilbert (k - 1)))).leftAct c) =
      ((mkFredholmFinPair SpadOp hSpad_L hSpad_R).leftAct c).comp Vshuffle.toAdjointable :=
  Adjointable.ext fun p => by
    have hl := directSum_leftAct_smul_apply
      (E₁ := (coreBimodule E).directSum (swapKasparovMod (StdHilbert B) countablyGenerated_stdHilbert))
      (E₂ := swapKasparovMod (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
        (countablyGenerated_fin_stdHilbert (k - 1)))
      c (directSum_leftAct_smul_apply c (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) p
    exact (congrArg Vshuffle.toAdjointable hl).trans (Vshuffle.toAdjointable.map_smul c p)

private lemma kasparov_finPair_h3 {k : ℕ} (hk_pos : 0 < k)
    (E : KasparovBimodule ℂ B)
    (U₀ : AdjointableEquiv B (DirectSumMod B (evenMod E) (StdHilbert B)) (StdHilbert B))
    (U₁ : AdjointableEquiv B (DirectSumMod B (oddMod E) (StdHilbert B)) (StdHilbert B))
    (Vshuffle : AdjointableEquiv B
      (DirectSumMod B
        (DirectSumMod B (DirectSumMod B (evenMod E) (oddMod E))
          (DirectSumMod B (StdHilbert B) (StdHilbert B)))
        (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))))
      (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
        (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))))
    (hV_coord1 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).1 i =
      if hi : i.val = 0 then U₀ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.1, p.1.2.1))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.1 ⟨i.val - 1, by omega⟩)
    (hV_coord2 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).2 i =
      if hi : i.val = 0 then U₁ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.2, p.1.2.2))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.2 ⟨i.val - 1, by omega⟩)
    (S' : Adjointable B (StdHilbert B) (StdHilbert B))
    (hS'_def : S' = U₁.toAdjointable.comp
      ((diagOp (fredholmOp E) (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable))
    (SpadOp : Adjointable B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
      (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_coord : ∀ v (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) (SpadOp v) i =
        if hi : i.val = 0 then S' (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v ⟨0, hk_pos⟩)
        else WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v i)
    (hSpad_adj_coord : ∀ v (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) (SpadOp.adj v) i =
        if hi : i.val = 0 then S'.adj (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v ⟨0, hk_pos⟩)
        else WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v i)
    (hSpad_L : SpadOp.adj.comp SpadOp -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_R : SpadOp.comp SpadOp.adj -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))) :
    Vshuffle.toAdjointable.comp
      (((coreBimodule E).directSum (swapKasparovMod (StdHilbert B) countablyGenerated_stdHilbert)).directSum
        (swapKasparovMod (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (countablyGenerated_fin_stdHilbert (k - 1)))).op =
      (mkFredholmFinPair SpadOp hSpad_L hSpad_R).op.comp Vshuffle.toAdjointable := by
  let Mtail := WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)
  let D1 := swapKasparovMod (StdHilbert B) countablyGenerated_stdHilbert
  let Drest := swapKasparovMod Mtail (countablyGenerated_fin_stdHilbert (k - 1))
  have hsrc_op : (((coreBimodule E).directSum D1).directSum Drest).op =
      diagOp (diagOp (blockOp2 0 (fredholmOp E).adj (fredholmOp E) 0)
        (blockOp2 0 (Adjointable.id B (StdHilbert B)) (Adjointable.id B (StdHilbert B)) 0))
        (blockOp2 0 (Adjointable.id B Mtail) (Adjointable.id B Mtail) 0) := by
    rw [directSum_op_eq, directSum_op_eq,
      show D1.op = blockOp2 0 (Adjointable.id B (StdHilbert B)) (Adjointable.id B (StdHilbert B)) 0 from
        swapOp_eq_blockOp2,
      show Drest.op = blockOp2 0 (Adjointable.id B Mtail) (Adjointable.id B Mtail) 0 from
        swapOp_eq_blockOp2]
    rfl
  exact (congrArg (Adjointable.comp Vshuffle.toAdjointable) hsrc_op).trans
    (vshuffle_op_comm hk_pos E U₀ U₁ Vshuffle hV_coord1 hV_coord2 (fredholmOp E) S' hS'_def
      SpadOp hSpad_coord hSpad_adj_coord)

private lemma kasparov_unitaryEquiv_finPair {k : ℕ} (hk_pos : 0 < k)
    (E : KasparovBimodule ℂ B)
    (U₀ : AdjointableEquiv B (DirectSumMod B (evenMod E) (StdHilbert B)) (StdHilbert B))
    (U₁ : AdjointableEquiv B (DirectSumMod B (oddMod E) (StdHilbert B)) (StdHilbert B))
    (Vshuffle : AdjointableEquiv B
      (DirectSumMod B
        (DirectSumMod B (DirectSumMod B (evenMod E) (oddMod E))
          (DirectSumMod B (StdHilbert B) (StdHilbert B)))
        (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))))
      (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
        (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))))
    (hV_coord1 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).1 i =
      if hi : i.val = 0 then U₀ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.1, p.1.2.1))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.1 ⟨i.val - 1, by omega⟩)
    (hV_coord2 : ∀ p (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        (WithCStarModule.equiv Bᵐᵒᵖ _ (Vshuffle p)).2 i =
      if hi : i.val = 0 then U₁ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.2, p.1.2.2))
      else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.2 ⟨i.val - 1, by omega⟩)
    (S' : Adjointable B (StdHilbert B) (StdHilbert B))
    (hS'_def : S' = U₁.toAdjointable.comp
      ((diagOp (fredholmOp E) (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable))
    (SpadOp : Adjointable B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))
      (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_coord : ∀ v (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) (SpadOp v) i =
        if hi : i.val = 0 then S' (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v ⟨0, hk_pos⟩)
        else WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v i)
    (hSpad_adj_coord : ∀ v (i : Fin k),
      WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) (SpadOp.adj v) i =
        if hi : i.val = 0 then S'.adj (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v ⟨0, hk_pos⟩)
        else WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v i)
    (hSpad_L : SpadOp.adj.comp SpadOp -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)))
    (hSpad_R : SpadOp.comp SpadOp.adj -
      Adjointable.id B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)) ∈
      compactClosedStarIdeal B (WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B))) :
    KasparovBimodule.UnitaryEquiv
      (((coreBimodule E).directSum (swapKasparovMod (StdHilbert B) countablyGenerated_stdHilbert)).directSum
        (swapKasparovMod (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
          (countablyGenerated_fin_stdHilbert (k - 1))))
      (mkFredholmFinPair SpadOp hSpad_L hSpad_R) :=
  ⟨Vshuffle,
    kasparov_finPair_h1 hk_pos E U₀ U₁ Vshuffle hV_coord1 hV_coord2 SpadOp hSpad_L hSpad_R,
    kasparov_finPair_h2 E Vshuffle SpadOp hSpad_L hSpad_R,
    kasparov_finPair_h3 hk_pos E U₀ U₁ Vshuffle hV_coord1 hV_coord2 S' hS'_def SpadOp
      hSpad_coord hSpad_adj_coord hSpad_L hSpad_R⟩

/-- Injectivity of `KK.toK0 : KK(ℂ, B) →+ K₀(B)` (via `K1.exact_map_indexMap` and
`K0.unitary_lift_pathComponentOne`). -/
theorem KK.toK0_injective : Function.Injective (KK.toK0 (B := B)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Quotient.ind with
  | _ E =>
    let E0 := evenMod E
    let E1m := oddMod E
    let S := fredholmOp E
    let Ecore : KasparovBimodule ℂ B := coreBimodule E
    have hx_core : KK.mk E = KK.mk Ecore := kasparov_mk_eq_core E
    -- Step 4: stabilize `E0 ⊕ ℋ_B ≃ ℋ_B` and `E1m ⊕ ℋ_B ≃ ℋ_B`, then lift `diagSum (π S') 1_{k-1}` to a unitary!
    have hcg0 : CountablyGenerated B (evenMod E) :=
      RangeProj.countablyGenerated (q := evenProj E) (hq := evenProj_isStarProjection E) E.countablyGenerated
    have hcg1 : CountablyGenerated B (oddMod E) :=
      RangeProj.countablyGenerated (q := oddProj E) (hq := oddProj_isStarProjection E) E.countablyGenerated
    let U₀ : AdjointableEquiv B (DirectSumMod B (evenMod E) (StdHilbert B)) (StdHilbert B) :=
      kasparov_stabilization (E := evenMod E) hcg0
    let U₁ : AdjointableEquiv B (DirectSumMod B (oddMod E) (StdHilbert B)) (StdHilbert B) :=
      kasparov_stabilization (E := oddMod E) hcg1
    let S' : Adjointable B (StdHilbert B) (StdHilbert B) := U₁.toAdjointable.comp ((diagOp S (Adjointable.id B (StdHilbert B))).comp U₀.symm.toAdjointable)
    have hL' : S'.adj.comp S' - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B) := by
      rw [conj_diagOp_left_sub_id S U₀ U₁]
      have hK0 : diagOp (S.adj.comp S - Adjointable.id B (evenMod E)) (0 : Adjointable B (StdHilbert B) (StdHilbert B)) ∈
          compactClosedStarIdeal B (DirectSumMod B (evenMod E) (StdHilbert B)) :=
        diagOp_mem_compact (B := B) (E₁ := evenMod E) (E₂ := StdHilbert B)
          (fredholmOp_left_compact E) (compactClosedStarIdeal B (StdHilbert B)).zero_mem
      exact comp_compact_comp_r (F := DirectSumMod B (evenMod E) (StdHilbert B)) (G := StdHilbert B)
        U₀.toAdjointable U₀.symm.toAdjointable hK0
    have hR' : S'.comp S'.adj - Adjointable.id B (StdHilbert B) ∈ compactClosedStarIdeal B (StdHilbert B) := by
      rw [conj_diagOp_right_sub_id S U₀ U₁]
      have hK1 : diagOp (S.comp S.adj - Adjointable.id B (oddMod E)) (0 : Adjointable B (StdHilbert B) (StdHilbert B)) ∈
          compactClosedStarIdeal B (DirectSumMod B (oddMod E) (StdHilbert B)) :=
        diagOp_mem_compact (B := B) (E₁ := oddMod E) (E₂ := StdHilbert B)
          (fredholmOp_right_compact E) (compactClosedStarIdeal B (StdHilbert B)).zero_mem
      exact comp_compact_comp_r (F := DirectSumMod B (oddMod E) (StdHilbert B)) (G := StdHilbert B)
        U₁.toAdjointable U₁.symm.toAdjointable hK1
    have hidx0 : K1.indexMap (φ := compactIncl B (StdHilbert B))
        (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
        (compactIncl_injective (B := B) (E := StdHilbert B))
        (calkinMk_surjective (B := B) (E := StdHilbert B)) (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))
        ((K1.equivK1Unital (Calkin B (StdHilbert B))).symm
          (K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S' hL' hR')))) = 0 := by
      have h0 : fredholmIndexWith S (fredholmOp_left_compact E) (fredholmOp_right_compact E) U₀ U₁ = 0 :=
        (fredholmIndexWith_indep S (fredholmOp_left_compact E) (fredholmOp_right_compact E)
          (kasparov_stabilization _) U₀ (kasparov_stabilization _) U₁).symm.trans hx
      exact (AddEquiv.map_eq_zero_iff (K0.compactEquiv B)).mp h0
    let π := calkinMk B (StdHilbert B)
    let L := Adjointable B (StdHilbert B) (StdHilbert B)
    let Q := Calkin B (StdHilbert B)
    obtain ⟨y, hy⟩ := ((K1.exact_map_indexMap (φ := compactIncl B (StdHilbert B))
      (ψ := (calkinMk B (StdHilbert B)).toNonUnitalStarAlgHom)
      (compactIncl_injective (B := B) (E := StdHilbert B))
      (calkinMk_surjective (B := B) (E := StdHilbert B)) (exact_compactIncl_calkinMk (B := B) (E := StdHilbert B))) _).mp hidx0
    let πU : Adjointable B (StdHilbert B) (StdHilbert B) →⋆ₐ[ℂ] Calkin B (StdHilbert B) :=
      calkinMk B (StdHilbert B)
    have hπU_cont : Continuous πU :=
      AddMonoidHomClass.continuous_of_bound πU 1 (fun x => by
        change ‖CStarQuotient.mk (compactClosedStarIdeal B (StdHilbert B)) x‖ ≤ 1 * ‖x‖
        rw [one_mul]; exact CStarQuotient.norm_mk_le _ x)
    have hK1_eq : K1Unital.map πU hπU_cont
        (K1.equivK1Unital (Adjointable B (StdHilbert B) (StdHilbert B)) y) =
        K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S' hL' hR')) := by
      have := congrArg (K1.equivK1Unital (Calkin B (StdHilbert B))) hy
      rw [AddEquiv.apply_symm_apply, Suspension.equivK1Unital_map_of_unital πU] at this
      exact this
    rcases Quotient.exists_rep (K1.equivK1Unital L y) with ⟨⟨m, V⟩, hV⟩
    have hcls_eq : K1Unital.classOf (unitaryMapMat πU V) =
        K1Unital.classOf (mat1Unitary (calkinUnitaryOfFredholm S' hL' hR')) := by
      rw [← hK1_eq, ← hV]; rfl
    obtain ⟨k, hmk, h1k, hj⟩ := Quotient.exact hcls_eq
    have hk_pos : 1 ≤ k := h1k
    let S_pad : Mat k L := fun i j =>
      if i.val = 0 ∧ j.val = 0 then S' else if i = j then 1 else 0
    have h1_mat : (unitaryEmbedTo h1k (mat1Unitary (calkinUnitaryOfFredholm S' hL' hR'))).1 =
        mapMat k πU S_pad := Matrix.ext fun i j => by
      rw [coe_unitaryEmbedTo_apply, mapMat_apply]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> by_cases hij : i = j <;>
        simp [S_pad, mat1Unitary, hi, hj, hij,
          show i.val < 1 ↔ i.val = 0 by omega, show j.val < 1 ↔ j.val = 0 by omega,
          show (calkinUnitaryOfFredholm S' hL' hR').1 = πU S' from rfl]
    have hS_pad_u : mapMat k πU S_pad ∈ unitary (Mat k Q) :=
      h1_mat ▸ (unitaryEmbedTo h1k (mat1Unitary (calkinUnitaryOfFredholm S' hL' hR'))).2
    let V_pad : unitary (Mat k L) := unitaryEmbedTo hmk V
    have hmul_pc : (⟨mapMat k πU S_pad, hS_pad_u⟩ : unitary (Mat k Q)) * (unitaryMapMat πU V_pad)⁻¹ ∈ pathComponent 1 :=
      joined_iff_mul_inv_mem_pathComponentOne.mp (by
        have heq1 : unitaryEmbedTo h1k (mat1Unitary (calkinUnitaryOfFredholm S' hL' hR')) =
            ⟨mapMat k πU S_pad, hS_pad_u⟩ := Subtype.ext h1_mat
        dsimp only [V_pad]
        rw [← heq1, unitaryMapMat_unitaryEmbedTo hmk πU V]; exact hj)
    let eL : Mat k L ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) L := CStarMatrix.ofMatrixStarAlgEquiv
    let eQ : Mat k Q ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) Q := CStarMatrix.ofMatrixStarAlgEquiv
    let eQL : Mat k Q ≃L[ℂ] CStarMatrix (Fin k) (Fin k) Q := CStarMatrix.ofMatrixL
    let piM : CStarMatrix (Fin k) (Fin k) L →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) Q :=
      (eQ.toStarAlgHom.comp (mapMat k πU)).comp eL.symm.toStarAlgHom
    have hpiM : Function.Surjective piM := fun M => by
      choose N hN using fun i j => calkinMk_surjective (B := B) (E := StdHilbert B) (eQ.symm M i j)
      refine ⟨eL N, eQ.symm.injective ?_⟩
      change eQ.symm (eQ (mapMat k πU (eL.symm (eL N)))) = eQ.symm M
      rw [StarAlgEquiv.symm_apply_apply]
      exact Matrix.ext fun i j => hN i j
    let uMul : unitary (Mat k Q) := ⟨mapMat k πU S_pad, hS_pad_u⟩ * (unitaryMapMat πU V_pad)⁻¹
    let uCS : unitary (CStarMatrix (Fin k) (Fin k) Q) :=
      ⟨eQ uMul.1, Unitary.mem_iff.mpr
        ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp uMul.2).1, map_one],
         by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp uMul.2).2, map_one]⟩⟩
    have huCS : uCS ∈ pathComponent 1 := by
      obtain ⟨γ⟩ := hmul_pc
      refine ⟨⟨⟨fun t => ⟨eQ (γ t).1, Unitary.mem_iff.mpr
          ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).1, map_one],
           by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).2, map_one]⟩⟩,
        (eQL.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩, ?_, ?_⟩⟩
      · apply Subtype.ext; change eQ (γ 0).1 = 1; rw [γ.source, Submonoid.coe_one, map_one]
      · apply Subtype.ext; change eQ (γ 1).1 = eQ uMul.1; rw [γ.target]
    obtain ⟨Wcs, -, hWcs⟩ := K0.unitary_lift_pathComponentOne hpiM huCS
    let W : unitary (Mat k L) :=
      ⟨eL.symm Wcs.1, Unitary.mem_iff.mpr
        ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp Wcs.2).1, map_one],
         by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp Wcs.2).2, map_one]⟩⟩
    have hW : mapMat k πU W.1 = uMul.1 :=
      eQ.injective (by simpa [piM, W, uCS] using hWcs)
    let Umat : unitary (Mat k L) := W * V_pad
    have hU_diff : ∀ i j : Fin k, Umat.1 i j - S_pad i j ∈ compactClosedStarIdeal B (StdHilbert B) := fun i j => by
      have hπ_eq : mapMat k πU Umat.1 = mapMat k πU S_pad := by
        change mapMat k πU (W.1 * V_pad.1) = mapMat k πU S_pad
        rw [map_mul, hW]
        change (mapMat k πU S_pad * star (mapMat k πU V_pad.1)) * mapMat k πU V_pad.1 = mapMat k πU S_pad
        have hV1 : star (mapMat k πU V_pad.1) * mapMat k πU V_pad.1 = 1 :=
          (Unitary.mem_iff.mp (unitaryMapMat πU V_pad).2).1
        rw [mul_assoc, hV1, mul_one]
      have h0 : π (Umat.1 i j - S_pad i j) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrFun (congrFun hπ_eq i) j)
      obtain ⟨K, hK⟩ := ((exact_compactIncl_calkinMk (B := B) (E := StdHilbert B)) _).mp h0
      exact hK ▸ K.2
    -- Step 5: build the bimodule `E_k` on `H^k ⊕ H^k` with operator `[[0, S_pad*], [S_pad, 0]]`,
    -- show `KK.mk Ecore = KK.mk E_k`, and perturb `S_pad` to `Umat`.
    let Hk : Type v := WithCStarModule Bᵐᵒᵖ (Fin k → StdHilbert B)
    let SpadOp := mkFinOp S_pad
    let Uop := mkFinOp Umat.1
    have hUop_unit : Uop.adj.comp Uop = Adjointable.id B Hk ∧ Uop.comp Uop.adj = Adjointable.id B Hk :=
      ⟨by rw [← mkFinOp_star, ← mkFinOp_mul, (Unitary.mem_iff.mp Umat.2).1, mkFinOp_one],
       by rw [← mkFinOp_star, ← mkFinOp_mul, (Unitary.mem_iff.mp Umat.2).2, mkFinOp_one]⟩
    have hSU_K : Uop - SpadOp ∈ compactClosedStarIdeal B Hk := by
      rw [show Uop - SpadOp = mkFinOp (Umat.1 - S_pad) from mkFinOp_sub Umat.1 S_pad]
      exact mkFinOp_compact _ hU_diff
    have hSpad_L : SpadOp.adj.comp SpadOp - Adjointable.id B Hk ∈ compactClosedStarIdeal B Hk := by
      rw [show SpadOp.adj.comp SpadOp - Adjointable.id B Hk =
          (finInl ⟨0, hk_pos⟩).comp ((S'.adj.comp S' - Adjointable.id B (StdHilbert B)).comp (finInl ⟨0, hk_pos⟩).adj) from
        mkFinOp_pad0_left hk_pos S']
      exact comp_compact_comp_r _ _ hL'
    have hSpad_R : SpadOp.comp SpadOp.adj - Adjointable.id B Hk ∈ compactClosedStarIdeal B Hk := by
      rw [show SpadOp.comp SpadOp.adj - Adjointable.id B Hk =
          (finInl ⟨0, hk_pos⟩).comp ((S'.comp S'.adj - Adjointable.id B (StdHilbert B)).comp (finInl ⟨0, hk_pos⟩).adj) from
        mkFinOp_pad0_right hk_pos S']
      exact comp_compact_comp_r _ _ hR'
    let D1 : KasparovBimodule ℂ B := swapKasparovMod (StdHilbert B) countablyGenerated_stdHilbert
    let Drest : KasparovBimodule ℂ B :=
      swapKasparovMod (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B)) (countablyGenerated_fin_stdHilbert (k - 1))
    have hD1_deg : D1.IsDegenerate := swapKasparovMod_isDegenerate (StdHilbert B) countablyGenerated_stdHilbert
    have hDrest_deg : Drest.IsDegenerate :=
      swapKasparovMod_isDegenerate (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
        (countablyGenerated_fin_stdHilbert (k - 1))
    let splitHk : AdjointableEquiv B (DirectSumMod B (StdHilbert B) (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))) Hk :=
      splitHkEquiv hk_pos
    let Vshuffle : AdjointableEquiv B
        (DirectSumMod B (DirectSumMod B (DirectSumMod B (evenMod E) (oddMod E))
          (DirectSumMod B (StdHilbert B) (StdHilbert B)))
          (DirectSumMod B (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))
            (WithCStarModule Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B))))
        (DirectSumMod B Hk Hk) :=
      (directSumMapEquiv
        (((directSumAssocEquiv (B := B)).trans
          (directSumMapEquiv (AdjointableEquiv.refl B _)
            (((directSumAssocEquiv (B := B)).symm.trans
              (directSumMapEquiv (directSumCommEquiv (B := B)) (AdjointableEquiv.refl B _))).trans
              (directSumAssocEquiv (B := B))))).trans
          ((directSumAssocEquiv (B := B)).symm.trans (directSumMapEquiv U₀ U₁)))
        (AdjointableEquiv.refl B _)).trans
        ((((directSumAssocEquiv (B := B)).trans
          (directSumMapEquiv (AdjointableEquiv.refl B _)
            (((directSumAssocEquiv (B := B)).symm.trans
              (directSumMapEquiv (directSumCommEquiv (B := B)) (AdjointableEquiv.refl B _))).trans
              (directSumAssocEquiv (B := B))))).trans
          (directSumAssocEquiv (B := B)).symm).trans (directSumMapEquiv splitHk splitHk))
    have hV_coord1 : ∀ p (i : Fin k),
        WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
          (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) (Vshuffle p)).1 i =
        if hi : i.val = 0 then U₀ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.1, p.1.2.1))
        else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.1 ⟨i.val - 1, by omega⟩ := fun p i => by
      change WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        ((WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)).symm _) i = _
      rw [Equiv.apply_symm_apply]
      split_ifs <;> rfl
    have hV_coord2 : ∀ p (i : Fin k),
        WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
          (WithCStarModule.equiv Bᵐᵒᵖ (Hk × Hk) (Vshuffle p)).2 i =
        if hi : i.val = 0 then U₁ ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.1.1.2, p.1.2.2))
        else WithCStarModule.equiv Bᵐᵒᵖ (Fin (k - 1) → StdHilbert B) p.2.2 ⟨i.val - 1, by omega⟩ := fun p i => by
      change WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)
        ((WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B)).symm _) i = _
      rw [Equiv.apply_symm_apply]
      split_ifs <;> rfl
    have hSpad_coord : ∀ (v : Hk) (i : Fin k),
        WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) (SpadOp v) i =
          if hi : i.val = 0 then S' (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v ⟨0, hk_pos⟩)
          else WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v i := fun v i => by
      rw [mkFinOp_apply_coord, Finset.sum_eq_single i]
      · by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, hk_pos⟩ := Fin.ext hi; subst hi0; simp [S_pad]
        · simp [S_pad, hi]
      · intro j _ hji
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · exact (hji (Fin.ext (by omega))).elim
        · simp [S_pad, hi, hj, hji.symm]
        · simp [S_pad, hi, hji.symm]
        · simp [S_pad, hi, hji.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hSpad_adj_coord : ∀ (v : Hk) (i : Fin k),
        WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) (SpadOp.adj v) i =
          if i.val = 0 then S'.adj (WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v ⟨0, hk_pos⟩)
          else WithCStarModule.equiv Bᵐᵒᵖ (Fin k → StdHilbert B) v i :=
      mkFinOp_pad0_adj_coord hk_pos S'
    have hEq_k : KasparovBimodule.UnitaryEquiv ((Ecore.directSum D1).directSum Drest)
        (mkFredholmFinPair SpadOp hSpad_L hSpad_R) :=
      kasparov_unitaryEquiv_finPair hk_pos E U₀ U₁ Vshuffle hV_coord1 hV_coord2 S' rfl
        SpadOp hSpad_coord hSpad_adj_coord hSpad_L hSpad_R
    have hzero : KK.mk (mkFredholmFinPair SpadOp hSpad_L hSpad_R) = 0 :=
      mkFredholmFinPair_eq_zero_of_compact_unitary SpadOp Uop hSpad_L hSpad_R hUop_unit hSU_K
    calc KK.mk E
        = KK.mk Ecore := hx_core
      _ = KK.mk ((Ecore.directSum D1).directSum Drest) := by
          rw [KK.mk_directSum, KK.mk_directSum, KK.mk_zero_of_isDegenerate hD1_deg,
            KK.mk_zero_of_isDegenerate hDrest_deg, add_zero, add_zero]
      _ = KK.mk (mkFredholmFinPair SpadOp hSpad_L hSpad_R) := KK.mk_eq_of_unitaryEquiv hEq_k
      _ = 0 := hzero

/-- **Classical isomorphism `KK(ℂ, B) ≃+ K₀(B)`** for every σ-unital $C^*$-algebra $B$
(Kasparov 1980; Blackadar §17.5.5). -/
noncomputable def KK.equivK0 (B : Type v) [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [IsSigmaUnital B] :
    KK ℂ B ≃+ K0 B :=
  AddEquiv.ofBijective KK.toK0
    ⟨KK.toK0_injective, fun x => ⟨K0.toKK x, KK.toK0_comp_toKK x⟩⟩

/-- Unital specialization: **`KK(ℂ, B) ≃+ K₀(B)`** (`K0Unital B`) for every unital $C^*$-algebra $B$. -/
noncomputable def KK.equivK0Unital (B : Type v) [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] :
    KK ℂ B ≃+ K0Unital B :=
  (KK.equivK0 B).trans (K0.equivK0Unital B)

/-- Concrete non-vacuous witness: **`KK(ℂ, ℂ) ≃+ ℤ`**. -/
noncomputable def kkComplexEquiv : KK ℂ ℂ ≃+ ℤ :=
  (KK.equivK0 ℂ).trans k0ComplexEquiv

instance instNontrivialKKComplex : Nontrivial (KK ℂ ℂ) :=
  kkComplexEquiv.symm.injective.nontrivial

end Main

end TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory
