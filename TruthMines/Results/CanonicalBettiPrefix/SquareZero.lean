module

public import TruthMines.Results.CanonicalBettiPrefix.RationalModule
public import TruthMines.Results.CanonicalBettiPrefix.Series
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory ModuleCat Module IsLocalRing TruthMines.Core.RingTheory.LocalHomological
open scoped TensorProduct

abbrev sq (e : ℕ) := AugAlg.square e

/-- The actual rational dimension of the square-zero algebra. -/
theorem square_dim (e : ℕ) : Module.finrank ℚ (sq e) = e+1 := by
  change Module.finrank ℚ (ℚ × (Fin e → ℚ)) = e+1
  rw [Module.finrank_prod,Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  omega

theorem square_radical_mul (e : ℕ) {r s : sq e}
    (hr : r ∈ maximalIdeal (sq e)) (hs : s ∈ maximalIdeal (sq e)) : r*s=0 := by
  rw [← (sq e).ker_eq] at hr hs
  change r.fst=0 at hr
  change s.fst=0 at hs
  change (r * s : TrivSqZeroExt ℚ (Fin e → ℚ)) = 0
  apply TrivSqZeroExt.ext
  · change r.fst*s.fst=0
    simp [hr]
  · change r.fst • s.snd + MulOpposite.op s.fst • r.snd = 0
    simp [hr,hs]

theorem square_mul_radical (e : ℕ) (x r : sq e) (hr : r∈maximalIdeal (sq e)) :
    x*r = (sq e).ε x • r := by
  rw [← (sq e).ker_eq] at hr
  change r.fst=0 at hr
  change (x * r : TrivSqZeroExt ℚ (Fin e → ℚ)) = x.fst • r
  apply TrivSqZeroExt.ext
  · change x.fst*r.fst=x.fst*r.fst
    rfl
  · change x.fst • r.snd + MulOpposite.op r.fst • x.snd = x.fst • r.snd
    simp [hr]

variable (A : AugAlg)

/-- Evaluate the actual canonical module as a rational functional. -/
def canEval (f : canonicalModule A) (x : A) : ℚ := canonicalQEquiv A f x

theorem canEval_smul (r : A) (f : canonicalModule A) (x : A) :
    canEval A (r • f) x = canEval A f (x*r) := rfl

theorem canEval_qsmul (c : ℚ) (f : (rationalRestriction A).obj (canonicalModule A)) (x : A) :
    canEval A (c • f) x = c * canEval A f x := by
  unfold canEval
  rw [map_smul]
  rfl

theorem canonical_ext {f g : canonicalModule A} (h : ∀ x, canEval A f x = canEval A g x) : f=g :=
  (canonicalQEquiv A).injective (LinearMap.ext h)

/-- The augmentation functional itself. -/
def augmentationFunctional : canonicalModule A := (canonicalQEquiv A).symm A.ε.toLinearMap

@[simp] theorem eval_augmentation (x : A) : canEval A (augmentationFunctional A) x = A.ε x := by
  simp [canEval,augmentationFunctional]

theorem augmentation_ne_zero : augmentationFunctional A ≠ 0 := by
  intro h
  have h' := congrArg (fun f => canEval A f 1) h
  rw [eval_augmentation,map_one] at h'
  change (1:ℚ) = (canonicalQEquiv A 0) 1 at h'
  simpa using h'

/-- The maximal-ideal multiple of the canonical dual of a nontrivial
square-zero algebra is the one-dimensional span of the augmentation. -/
theorem square_radical_dual (e : ℕ) (he : 0<e) :
    (((maximalIdeal (sq e)) • (⊤ : Submodule (sq e) ((rationalRestriction (sq e)).obj (canonicalModule (sq e))))).restrictScalars ℚ) =
      Submodule.span ℚ {(show (rationalRestriction (sq e)).obj (canonicalModule (sq e)) from augmentationFunctional (sq e))} := by
  let A := sq e
  let M := (rationalRestriction A).obj (canonicalModule A)
  change ((maximalIdeal A • (⊤ : Submodule A M)).restrictScalars ℚ) =
    Submodule.span ℚ {(show M from augmentationFunctional A)}
  apply le_antisymm
  · intro z hz
    change z∈maximalIdeal A • (⊤ : Submodule A M) at hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr f _
      have h : r • f = (canEval A f r : ℚ) • (show M from augmentationFunctional A) := by
        apply canonical_ext A
        intro x
        rw [canEval_smul,square_mul_radical e x r hr,canEval_qsmul,eval_augmentation]
        change (canonicalQEquiv A f) (A.ε x • r) = _
        rw [map_smul]
        exact mul_comm _ _
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    intro z hz
    have hz' : z = (show M from augmentationFunctional A) := by simpa using hz
    subst z
    let i : Fin e := ⟨0,he⟩
    let r : A := TrivSqZeroExt.inr (fun j : Fin e => if j=i then 1 else 0)
    let φ : Module.Dual ℚ A :=
      { toFun := fun x => x.snd i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let f : canonicalModule A := (canonicalQEquiv A).symm φ
    have hr : r∈maximalIdeal A := by rw [← A.ker_eq]; rfl
    have hf : canEval A f r = 1 := by simp [canEval,f,φ,r]
    have heq : r • f = augmentationFunctional A := by
      apply canonical_ext A; intro x
      rw [canEval_smul,square_mul_radical e x r hr,eval_augmentation]
      change (canonicalQEquiv A f) (A.ε x • r) = A.ε x
      rw [map_smul]
      change A.ε x * canEval A f r = A.ε x
      rw [hf,mul_one]
    rw [← heq]
    change r • (show M from f) ∈ maximalIdeal A • (⊤ : Submodule A M)
    exact Submodule.smul_mem_smul hr (Submodule.mem_top (x:=(show M from f)))

theorem square_canonical_rank_zero (e : ℕ) (he : 0<e) :
    canonicalBetti (sq e) 0 = e := by
  let A := sq e
  have h := coverRank_plus_radical A (canonicalModule A)
  rw [canonical_qdim,square_dim] at h
  have hd : qdim A (ModuleCat.of A (↥(maximalIdeal A • (⊤ : Submodule A (canonicalModule A))))) = 1 := by
    change Module.finrank ℚ (((maximalIdeal A) • (⊤ : Submodule A ((rationalRestriction A).obj (canonicalModule A)))).restrictScalars ℚ) = 1
    rw [square_radical_dual e he]
    exact finrank_span_singleton (show (show (rationalRestriction A).obj (canonicalModule A) from
      augmentationFunctional A) ≠ 0 from augmentation_ne_zero A)
  rw [hd] at h
  rw [canonicalBetti_rank]
  change coverRank A (canonicalModule A) = e
  omega

/-- Minimality places the image of every next syzygy in the radical of
its free term. -/
theorem next_in_radical (X : FiniteMod A) (y : X.next.obj) :
    X.incl y ∈ maximalIdeal A • (⊤ : Submodule A X.free) := by
  rw [← LinearMap.ker_tensorProductMk]
  change (1:ResidueField A) ⊗ₜ[A] (X.incl y) = 0
  have h := congrArg (fun f : (FiniteMod.residueTensor (R:=A)).obj X.next.obj ⟶
      (FiniteMod.residueTensor (R:=A)).obj X.free => f ((1:ResidueField A) ⊗ₜ[A] y))
      X.residueTensor_incl_zero
  exact h

/-- The radical of a free module over the square-zero algebra is killed
by the maximal ideal, hence so is every positive minimal syzygy. -/
theorem square_next_annihilated (e : ℕ) (X : FiniteMod (sq e))
    (r : sq e) (hr : r∈maximalIdeal (sq e)) (y : X.next.obj) : r • y = 0 := by
  apply X.incl_injective
  rw [map_smul,map_zero]
  have hz := next_in_radical (sq e) X y
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro s hs x _
    rw [← mul_smul,square_radical_mul e hr hs,zero_smul]
  · intro x y hx hy
    rw [smul_add,hx,hy,add_zero]

theorem coverRank_eq_qdim_of_annihilated (M : ModuleCat A) [Module.Finite A M]
    (h : ∀ r∈maximalIdeal A, ∀ x : M, r • x = 0) : coverRank A M = qdim A M := by
  have hr : maximalIdeal A • (⊤ : Submodule A M) = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    change z=0
    exact Submodule.smul_induction_on hz (fun r hr x _ => h r hr x) (by intros; simp [*])
  have he := coverRank_plus_radical A M
  rw [hr] at he
  have hd : qdim A (ModuleCat.of A (⊥ : Submodule A M))=0 := by
    haveI : Subsingleton ((rationalRestriction A).obj (ModuleCat.of A (⊥ : Submodule A M))) :=
      inferInstanceAs (Subsingleton (↥(⊥ : Submodule A M)))
    exact Module.finrank_zero_of_subsingleton
  simpa [hd] using he

theorem square_next_rank_dim (e : ℕ) (X : FiniteMod (sq e)) :
    X.next.rank 0 = qdim (sq e) X.next.obj :=
  coverRank_eq_qdim_of_annihilated (sq e) _ (square_next_annihilated e X)

/-- Every positive syzygy has the same minimal generator number as its
rational dimension. The length identity gives the factor e recurrence. -/
theorem square_rank_step (e : ℕ) (X : FiniteMod (sq e)) (n : ℕ) :
    X.rank (n+2) = e * X.rank (n+1) := by
  let Y := X.syzygy (n+1)
  have hr : Y.rank 0 = qdim (sq e) Y.obj := square_next_rank_dim e (X.syzygy n)
  have hs : Y.next.rank 0 = qdim (sq e) Y.next.obj := square_next_rank_dim e Y
  have h := qdim_cover (sq e) Y
  rw [qdim_free,square_dim,← hr,← hs] at h
  change Y.next.rank 0 = e*Y.rank 0
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (Y.rank 0) e] at h
  omega

theorem square_canonical_rank_one (e : ℕ) (he : 0<e) :
    canonicalBetti (sq e) 1 = e^2-1 := by
  let X := canonicalFiniteMod (sq e)
  have hr : X.rank 0 = e := (canonicalBetti_rank (sq e) 0).symm.trans (square_canonical_rank_zero e he)
  have h := qdim_cover (sq e) X
  rw [qdim_free,square_dim,hr,← square_next_rank_dim] at h
  change X.rank 1 + qdim (sq e) (canonicalModule (sq e)) = _ at h
  rw [canonical_qdim,square_dim] at h
  rw [canonicalBetti_rank]
  change X.rank 1 = e^2-1
  rw [Nat.mul_add,Nat.mul_one,← pow_two] at h
  omega

theorem square_canonical_rank_succ (e : ℕ) (he : 0<e) (n : ℕ) :
    canonicalBetti (sq e) (n+1) = (e^2-1)*e^n := by
  induction n with
  | zero => simpa using square_canonical_rank_one e he
  | succ n ih =>
    rw [canonicalBetti_rank,square_rank_step,← canonicalBetti_rank,ih,pow_succ e n]
    ac_rfl

theorem square_series (e : ℕ) (he : 0<e) :
    PowerSeries.mk (fun n => (canonicalBetti (sq e) n:ℚ)) = squareSeries e := by
  ext n
  cases n with
  | zero => simp [square_canonical_rank_zero e he,squareSeries_zero]
  | succ n =>
    rw [PowerSeries.coeff_mk,square_canonical_rank_succ e he,squareSeries_succ]
    push_cast [Nat.cast_sub (by nlinarith : 1 ≤ e^2)]
    rfl

end TruthMines.Results.CanonicalBettiPrefix
