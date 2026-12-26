/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedArchimedeanBound
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.EulerBlockCoordinates
public import Mathlib.Topology.Algebra.Group.Units

/-! # Actual full Archimedean unit action in finite matrix coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped Classical Matrix Matrix.Norms.Operator
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The real finite-dimensional matrix algebra over all infinite
completions, using the actual arithmetic labels. -/
abbrev ArchMatrixAlgebra (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  (w : InfinitePlace K) → Matrix (Fin n) (Fin n) (Place.inf w).Completion

local notation "R" => ArchMatrixAlgebra (n+1) K
local notation "G" => AdelicGL (n+1) K
local notation "T" => eulerExceptionalBlock (∅ : Finset (FinPlace K))

def archBlockCoordinates (g : Rˣ) (v : T) : PlaceGL (n+1) v.val :=
  match v.val with
  | .inf w => ContinuousMulEquiv.piUnits g w
  | .fin _ => 1

def archUnitEmbedFun (g : Rˣ) : G := eulerBlockMatrix T (archBlockCoordinates g)

@[simp] private theorem archUnitEmbedFun_eval_inf (g : Rˣ) (w : InfinitePlace K) :
    adelicGLEval (n+1) (.inf w) (archUnitEmbedFun g)=ContinuousMulEquiv.piUnits g w := by
  rw [archUnitEmbedFun,adelicGLEval_eulerBlockMatrix,
    dif_pos (place_inf_mem_eulerExceptionalBlock _ _)]
  rfl

@[simp] private theorem archUnitEmbedFun_eval_fin (g : Rˣ) (v : FinPlace K) :
    adelicGLEval (n+1) (.fin v) (archUnitEmbedFun g)=1 := by
  rw [archUnitEmbedFun,adelicGLEval_eulerBlockMatrix,
    dif_neg (by simp)]

/-- The simultaneous native right-translation subgroup at all infinite
places, with identity at every finite place. -/
def archUnitEmbed : Rˣ→*G where
  toFun := archUnitEmbedFun
  map_one' := by
    apply (adelicGLRestrictedProductEquiv (n+1) K).injective
    apply Subtype.ext
    funext v
    change adelicGLEval (n+1) v (archUnitEmbedFun 1)=adelicGLEval (n+1) v 1
    cases v <;> simp
  map_mul' a b := by
    apply (adelicGLRestrictedProductEquiv (n+1) K).injective
    apply Subtype.ext
    funext v
    change adelicGLEval (n+1) v (archUnitEmbedFun (a*b))=
      adelicGLEval (n+1) v (archUnitEmbedFun a*archUnitEmbedFun b)
    cases v <;> simp

theorem continuous_archUnitEmbed : Continuous (archUnitEmbed (K:=K) (n:=n)) := by
  change Continuous (fun g : Rˣ=>eulerBlockMatrix T (archBlockCoordinates g))
  apply (continuous_eulerBlockMatrix T).comp
  apply continuous_pi
  rintro ⟨v,hv⟩
  cases v with
  | inf w => exact (continuous_apply w).comp ContinuousMulEquiv.piUnits.continuous
  | fin v => exact continuous_const

@[simp] theorem adelicGLEval_archUnitEmbed_inf (g : Rˣ) (w : InfinitePlace K) :
    adelicGLEval (n+1) (.inf w) (archUnitEmbed g)=ContinuousMulEquiv.piUnits g w :=
  archUnitEmbedFun_eval_inf g w

@[simp] theorem adelicGLEval_archUnitEmbed_fin (g : Rˣ) (v : FinPlace K) :
    adelicGLEval (n+1) (.fin v) (archUnitEmbed g)=1 := archUnitEmbedFun_eval_fin g v

variable (w : InfinitePlace K)
local notation "Fv" => Place.Completion (Place.inf w)
local notation "J" => PlaceGL (n+1) (Place.inf w)

/-- Single infinite-place matrices are inserted into the actual
simultaneous Archimedean unit algebra; the other factors are identities. -/
def archUnitSingle : J→*Rˣ :=
  ContinuousMulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.mulSingle (fun w : InfinitePlace K=>PlaceGL (n+1) (.inf w)) w)

theorem archUnitEmbed_single (a : J) :
    archUnitEmbed (archUnitSingle w a)=placeGLEmbed (n+1) (.inf w) a := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext v
  change adelicGLEval (n+1) v (archUnitEmbed (archUnitSingle w a))=
    adelicGLEval (n+1) v (placeGLEmbed (n+1) (.inf w) a)
  cases v with
  | fin v => simp
  | inf v =>
    rw [adelicGLEval_archUnitEmbed_inf]
    change (ContinuousMulEquiv.piUnits (M:=fun w : InfinitePlace K=>
      Matrix (Fin (n+1)) (Fin (n+1)) (Place.inf w).Completion))
      ((ContinuousMulEquiv.piUnits (M:=fun w : InfinitePlace K=>
      Matrix (Fin (n+1)) (Fin (n+1)) (Place.inf w).Completion)).symm
      (Pi.mulSingle w a)) v=_
    rw [ContinuousMulEquiv.apply_symm_apply]
    by_cases h : v=w
    · subst v; simp
    · rw [Pi.mulSingle_eq_of_ne h,adelicGLEval_placeGLEmbed_ne _ (fun he=>h (Place.inf.inj he))]

/-- The single infinite-place group immersion is an affine map in
the genuine product matrix coordinates. This lets the rank-by-rank
mirabolic construction retain smoothness at all infinite places. -/
def archPlaceAffineGLMap : AffineGLMap (n+1) Fv R where
  action := archUnitSingle w
  linear := (LinearMap.single ℝ (fun w : InfinitePlace K=>Matrix (Fin (n+1)) (Fin (n+1))
    (Place.inf w).Completion) w).toContinuousLinearMap
  offset := 1-LinearMap.single ℝ (fun w : InfinitePlace K=>Matrix (Fin (n+1)) (Fin (n+1))
    (Place.inf w).Completion) w 1
  val_eq a := by
    ext v i j
    change (Pi.mulSingle (M:=fun w : InfinitePlace K=>PlaceGL (n+1) (.inf w)) w a v).val i j =
      (Pi.single (M:=fun w : InfinitePlace K=>Matrix (Fin (n+1)) (Fin (n+1))
        (Place.inf w).Completion) w a.val v +
      (1 - Pi.single (M:=fun w : InfinitePlace K=>Matrix (Fin (n+1)) (Fin (n+1))
        (Place.inf w).Completion) w 1 v)) i j
    by_cases h : v=w
    · subst v
      simp
    · simp [Pi.mulSingle_eq_of_ne h,Pi.single_eq_of_ne h]

/-- A column lying in a true upper unipotent group has norm-one
adelic determinant under the actual single-place insertion. -/
theorem archUnitEmbed_single_unipotent (u : Gn.N (n+1) Fv) :
    determinantModulus (n+1) K (archUnitEmbed ((archPlaceAffineGLMap w).action u.val))=1 := by
  change determinantModulus (n+1) K (archUnitEmbed (archUnitSingle w u.val))=1
  rw [archUnitEmbed_single]
  exact determinantModulus_placeGLEmbed_of_det_one _ _ u.property.det

/-- Uniform growth of the true adelic height on all determinant-one
Archimedean column families, measured in the real product matrix norm. -/
theorem weightedTranslateBound_archProduct_column {V : Type*} [NormedAddCommGroup V]
    (k : ℕ) (col : V→Rˣ)
    (hdet : ∀ u,determinantModulus (n+1) K (archUnitEmbed (col u))=1)
    (C : ℝ) (hC : 0≤C)
    (hval : ∀ u,‖(col u:R)‖≤C*(1+‖u‖))
    (hinv : ∀ u,‖(((col u)⁻¹:Rˣ):R)‖≤C*(1+‖u‖)) :
    ∃ (q : ℕ) (B : ℝ),0≤B ∧ ∀ u,weightedTranslateBound k (archUnitEmbed (col u))≤
      B*(1+‖u‖)^q := by
  let d := ∑ v∈T,v.deg
  let D : ℝ := max 1 C
  have hD : 1≤D := le_max_left ..
  have hN : (1:ℝ)≤(n+1:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨d*k,((n+1:ℝ)*D)^(d*k),pow_nonneg
    (mul_nonneg (zero_le_one.trans hN) (zero_le_one.trans hD)) _,fun u=>?_⟩
  have hu : 1≤1+‖u‖ := by linarith [norm_nonneg u]
  have hlocal (v : Place K) (hv : v∈T) :
      localMultiplicativeGLHeight v (adelicGLEval (n+1) v (archUnitEmbed (col u)))≤
        ((n+1:ℝ)*D*(1+‖u‖))^v.deg := by
    cases v with
    | fin v => simp at hv
    | inf w =>
      rw [adelicGLEval_archUnitEmbed_inf]
      have huE : unitEntryMaxNorm (ContinuousMulEquiv.piUnits (col u) w)≤D*(1+‖u‖) := by
        apply unitEntryMaxNorm_le _ (one_le_mul_of_one_le_of_one_le hD hu)
        · intro i j
          refine (norm_arch_matrix_entry_le w _ _ _).trans ?_
          change ‖(col u).val w‖≤_
          exact (norm_le_pi_norm _ w).trans ((hval u).trans
            (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hu)))
        · intro i j
          refine (norm_arch_matrix_entry_le w _ _ _).trans ?_
          change ‖(col u)⁻¹.val w‖≤_
          exact (norm_le_pi_norm _ w).trans ((hinv u).trans
            (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hu)))
      unfold localMultiplicativeGLHeight
      rw [matrixHeightPlaceScale]
      apply pow_le_pow_left₀
        (mul_nonneg (by positivity) (zero_le_one.trans (one_le_unitEntryMaxNorm _)))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left huE (by positivity)
  rw [weightedTranslateBound_normOne _ _ (hdet u)]
  have hSupp : Function.mulSupport (fun v : Place K=>localMultiplicativeGLHeight v
      (adelicGLEval (n+1) v (archUnitEmbed (col u))))⊆(T:Set (Place K)) := by
    intro v hv
    by_contra hn
    cases v with
    | inf w => exact hn (place_inf_mem_eulerExceptionalBlock _ w)
    | fin v =>
      apply hv
      change localMultiplicativeGLHeight (.fin v) (adelicGLEval (n+1) (.fin v)
        (archUnitEmbed (col u)))=1
      rw [adelicGLEval_archUnitEmbed_fin]
      exact localMultiplicativeGLHeight_integral v ((finitePlaceIntegralSubgroup (n+1) v).one_mem)
  unfold multiplicativeGLHeight
  rw [finprod_eq_prod_of_mulSupport_subset _ hSupp]
  calc
    _ ≤ (∏ v∈T,((n+1:ℝ)*D*(1+‖u‖))^v.deg)^k := by
      apply pow_le_pow_left₀ (Finset.prod_nonneg fun v _=>zero_le_one.trans
        (one_le_localMultiplicativeGLHeight v _))
      exact Finset.prod_le_prod₀
        (fun v _=>zero_le_one.trans (one_le_localMultiplicativeGLHeight v _)) hlocal
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,←pow_mul,mul_pow]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
