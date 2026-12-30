module

public import TruthMines.Results.FiniteDimensionalRotationStability.Statement
public import TruthMines.Results.FiniteDimensionalRotationStability.LpBanachMazur
public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.ScalarRestriction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 1: Orbit-defect Banach–Mazur estimate, sharpness, and cutoff `δ < 1`

Proves:
- `orbitDefect_banachMazur_bound_proof`: for any nonzero finite-dimensional normed space `X` over
  `𝕂 ∈ {ℝ, ℂ}` with `δ_X < 1`, `d_BM(X, ℓ_2^n) ≤ (1 - δ_X^2)^(-1/2)`.
- `orbitDefect_banachMazur_sharp_proof`: equality holds for regular `(4j + 2)`-gon real planes
  (`j ≥ 1`) with `δ_X = sin(π / (4j + 2)) → 0`, and real `ℓ_∞^n` satisfies `δ ≤ 1` with
  `d_BM(ℓ_∞^n, ℓ_2^n) = √n`.
-/

open scoped ENNReal RealInnerProductSpace InnerProductSpace BigOperators

@[expose] public section

namespace TruthMines.Results.FiniteDimensionalRotationStability

/-! ### Isometry-invariant Hermitian Euclidean model -/

section HermitianModel

/-- Type wrapper used to equip `X` with an auxiliary inner-product norm without creating
a `NormedAddCommGroup` diamond with the original norm on `X`. -/
@[ext]
private structure WithInvInner (X : Type*) where
  val : X

private instance {X : Type*} [AddCommGroup X] : AddCommGroup (WithInvInner X) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg WithInvInner.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg WithInvInner.mk (zero_add a.val)
  add_zero a := congrArg WithInvInner.mk (add_zero a.val)
  nsmul_zero a := congrArg WithInvInner.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg WithInvInner.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg WithInvInner.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg WithInvInner.mk (by
    change ((n.succ : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := congrArg WithInvInner.mk (by
    change (Int.negSucc n) • a.val = -(((n.succ : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul]; rfl)
  neg_add_cancel a := congrArg WithInvInner.mk (neg_add_cancel a.val)
  add_comm a b := congrArg WithInvInner.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg WithInvInner.mk (sub_eq_add_neg a.val b.val)

private instance {𝕂 X : Type*} [RCLike 𝕂] [AddCommGroup X] [Module 𝕂 X] :
    Module 𝕂 (WithInvInner X) where
  smul c a := ⟨c • a.val⟩
  one_smul a := congrArg WithInvInner.mk (one_smul 𝕂 a.val)
  mul_smul c d a := congrArg WithInvInner.mk (mul_smul c d a.val)
  smul_zero c := congrArg WithInvInner.mk (smul_zero c)
  smul_add c a b := congrArg WithInvInner.mk (smul_add c a.val b.val)
  add_smul c d a := congrArg WithInvInner.mk (add_smul c d a.val)
  zero_smul a := congrArg WithInvInner.mk (zero_smul 𝕂 a.val)

private def withInvInnerEquiv (𝕂 X : Type*) [RCLike 𝕂] [AddCommGroup X] [Module 𝕂 X] :
    X ≃ₗ[𝕂] WithInvInner X where
  toFun x := ⟨x⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Any `RCLike` scalar field is finite-dimensional over `ℝ`. -/
private lemma finiteDimensional_real_of_rclike (𝕂 : Type*) [RCLike 𝕂] :
    FiniteDimensional ℝ 𝕂 := by
  refine Module.Finite.of_fg_top ⟨{(1 : 𝕂), (RCLike.I : 𝕂)}, ?_⟩
  rw [eq_top_iff]
  intro c _
  have h1 : (1 : 𝕂) ∈ Submodule.span ℝ ({(1 : 𝕂), (RCLike.I : 𝕂)} : Finset 𝕂) :=
    Submodule.subset_span (by simp)
  have hI : (RCLike.I : 𝕂) ∈ Submodule.span ℝ ({(1 : 𝕂), (RCLike.I : 𝕂)} : Finset 𝕂) :=
    Submodule.subset_span (by simp)
  have hmem : (RCLike.re c) • (1 : 𝕂) + (RCLike.im c) • (RCLike.I : 𝕂) ∈
      Submodule.span ℝ ({(1 : 𝕂), (RCLike.I : 𝕂)} : Finset 𝕂) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hI)
  have heq : (RCLike.re c) • (1 : 𝕂) + (RCLike.im c) • (RCLike.I : 𝕂) = c := by
    rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.re_add_im]
  rwa [heq] at hmem

/-- Over `𝕂 ∈ {ℝ, ℂ}`, every finite-dimensional normed space `X` admits a `𝕂`-linear
isomorphism `φ : X ≃ₗ[𝕂] EuclideanSpace 𝕂 (Fin (finrank 𝕂 X))` whose induced norm is preserved
by every `𝕂`-linear isometry of `X`. -/
theorem exists_hermitian_euclidean_model (𝕂 : Type*) [RCLike 𝕂]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕂 X] [FiniteDimensional 𝕂 X] :
    ∃ φ : X ≃ₗ[𝕂] EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 X)),
      ∀ (U : X ≃ₗᵢ[𝕂] X) (x : X), ‖φ (U x)‖ = ‖φ x‖ := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕂 X
  have : IsScalarTower ℝ 𝕂 X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : FiniteDimensional ℝ 𝕂 := finiteDimensional_real_of_rclike 𝕂
  have : FiniteDimensional ℝ X := Module.Finite.trans 𝕂 X
  obtain ⟨B, hs, hB, hi⟩ :=
    TruthMines.Core.Analysis.FiniteDimensionalIsometry.exists_isometryInvariant_form X
  have hB_pos : ∀ x : X, x ≠ 0 → 0 < B x x := fun x hx =>
    lt_of_lt_of_le
      (mul_pos (TruthMines.Core.Analysis.FiniteDimensionalIsometry.auerbachConst_pos _)
        (pow_pos (norm_pos_iff.mpr hx) 2))
      (hB x).1
  have hB_nonneg : ∀ x : X, 0 ≤ B x x := fun x =>
    le_trans (mul_nonneg (TruthMines.Core.Analysis.FiniteDimensionalIsometry.auerbachConst_pos _).le
      (sq_nonneg _)) (hB x).1
  have hB_I_inv : ∀ x y : X,
      RCLike.im (RCLike.I : 𝕂) = 1 →
      B ((RCLike.I : 𝕂) • x) ((RCLike.I : 𝕂) • y) = B x y := by
    intro x y hI1
    have hI_ne : (RCLike.I : 𝕂) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hI1; norm_num at hI1
    have hI_sq : (RCLike.I : 𝕂) * (RCLike.I : 𝕂) = -1 := RCLike.I_mul_I_of_nonzero hI_ne
    have hI_norm : ‖(RCLike.I : 𝕂)‖ = 1 := RCLike.norm_I_of_ne_zero hI_ne
    let gI : X ≃ₗᵢ[ℝ] X :=
      { toFun := fun z => (RCLike.I : 𝕂) • z
        invFun := fun z => (-(RCLike.I : 𝕂)) • z
        left_inv := fun z => by
          simp [smul_smul, neg_mul, hI_sq]
        right_inv := fun z => by
          simp [smul_smul, hI_sq]
        map_add' := fun a b => smul_add _ a b
        map_smul' := fun r a => by
          simp only [RingHom.id_apply, smul_comm r (RCLike.I : 𝕂) a]
        norm_map' := fun z => by
          change ‖(RCLike.I : 𝕂) • z‖ = ‖z‖
          rw [norm_smul, hI_norm, one_mul] }
    exact hi gI x y
  have hB_I_skew : ∀ x y : X,
      RCLike.im (RCLike.I : 𝕂) = 1 →
      B ((RCLike.I : 𝕂) • x) y = -B x ((RCLike.I : 𝕂) • y) := by
    intro x y hI1
    have hI_ne : (RCLike.I : 𝕂) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hI1; norm_num at hI1
    have hI_sq : (RCLike.I : 𝕂) * (RCLike.I : 𝕂) = -1 := RCLike.I_mul_I_of_nonzero hI_ne
    have h1 := hB_I_inv ((RCLike.I : 𝕂) • x) y hI1
    rw [smul_smul, hI_sq, neg_one_smul, map_neg, LinearMap.neg_apply] at h1
    linarith
  have hB_I_diag : ∀ x : X,
      RCLike.im (RCLike.I : 𝕂) = 1 →
      B x ((RCLike.I : 𝕂) • x) = 0 := by
    intro x hI1
    have h1 := hB_I_skew x x hI1
    rw [hs] at h1
    linarith
  let H : WithInvInner X → WithInvInner X → 𝕂 := fun a b =>
    ((B a.val b.val : ℝ) : 𝕂) - (RCLike.I : 𝕂) * ((B a.val ((RCLike.I : 𝕂) • b.val) : ℝ) : 𝕂)
  have hH_re : ∀ a b : WithInvInner X, RCLike.re (H a b) = B a.val b.val := by
    intro a b
    dsimp only [H]
    simp [RCLike.I_re]
  have hH_diag : ∀ a : WithInvInner X, H a a = ((B a.val a.val : ℝ) : 𝕂) := by
    intro a
    dsimp only [H]
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕂) with hI0 | hI1
    · simp [hI0]
    · rw [hB_I_diag a.val hI1]; simp
  let core : InnerProductSpace.Core 𝕂 (WithInvInner X) :=
    { inner := H
      conj_inner_symm := fun a b => by
        dsimp only [H]
        rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕂) with hI0 | hI1
        · simp [hI0, hs]
        · rw [map_sub, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.conj_I,
            hs b.val a.val, hs b.val ((RCLike.I : 𝕂) • a.val), hB_I_skew a.val b.val hI1]
          push_cast
          ring
      re_inner_nonneg := fun a => by
        rw [hH_re]; exact hB_nonneg a.val
      definite := fun a ha => by
        rw [hH_diag] at ha
        have h0 : B a.val a.val = 0 := by exact_mod_cast ha
        cases a with | mk x =>
        congr 1
        by_contra hx
        exact (hB_pos x hx).ne' h0
      add_left := fun a b c => by
        dsimp only [H]
        change ((B (a.val + b.val) c.val : ℝ) : 𝕂) -
            (RCLike.I : 𝕂) * ((B (a.val + b.val) ((RCLike.I : 𝕂) • c.val) : ℝ) : 𝕂) = _
        simp only [map_add, LinearMap.add_apply]
        ring
      smul_left := fun a b c => by
        rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕂) with hI0 | hI1
        · have hc_re : c = ((RCLike.re c : ℝ) : 𝕂) := by
            have h := (RCLike.re_add_im c).symm
            rw [hI0, mul_zero, add_zero] at h
            exact h
          have hsmul : c • a.val = (RCLike.re c) • a.val := by
            conv_lhs => rw [hc_re]
            rfl
          dsimp only [H]
          change ((B (c • a.val) b.val : ℝ) : 𝕂) -
              (RCLike.I : 𝕂) * ((B (c • a.val) ((RCLike.I : 𝕂) • b.val) : ℝ) : 𝕂) = _
          rw [hI0, hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
          simp only [zero_mul, sub_zero, RCLike.ofReal_mul]
          conv_rhs => rw [hc_re, RCLike.conj_ofReal]
        · have hI_ne : (RCLike.I : 𝕂) ≠ 0 := by
            intro h0; rw [h0, map_zero] at hI1; norm_num at hI1
          have hI_sq : (RCLike.I : 𝕂) * (RCLike.I : 𝕂) = -1 := RCLike.I_mul_I_of_nonzero hI_ne
          have hdecomp : c • a.val = (RCLike.re c) • a.val +
              (RCLike.im c) • ((RCLike.I : 𝕂) • a.val) := by
            conv_lhs => rw [← RCLike.re_add_im c]
            rw [add_smul, mul_smul]
            rfl
          have hconj : starRingEnd 𝕂 c =
              ((RCLike.re c : ℝ) : 𝕂) - ((RCLike.im c : ℝ) : 𝕂) * (RCLike.I : 𝕂) := by
            conv_lhs => rw [← RCLike.re_add_im c]
            rw [map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.conj_I]
            ring
          dsimp only [H]
          change ((B (c • a.val) b.val : ℝ) : 𝕂) -
              (RCLike.I : 𝕂) * ((B (c • a.val) ((RCLike.I : 𝕂) • b.val) : ℝ) : 𝕂) = _
          rw [hdecomp, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
            LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            hB_I_skew a.val b.val hI1, hB_I_inv a.val b.val hI1, hconj]
          push_cast
          have hmul : (RCLike.I : 𝕂) * ((RCLike.im c : ℝ) : 𝕂) =
              ((RCLike.im c : ℝ) : 𝕂) * (RCLike.I : 𝕂) := mul_comm _ _
          calc
            ((RCLike.re c : ℝ) : 𝕂) * ((B a.val b.val : ℝ) : 𝕂) +
                ((RCLike.im c : ℝ) : 𝕂) * -((B a.val ((RCLike.I : 𝕂) • b.val) : ℝ) : 𝕂) -
              (RCLike.I : 𝕂) * (((RCLike.re c : ℝ) : 𝕂) * ((B a.val ((RCLike.I : 𝕂) • b.val) : ℝ) : 𝕂) +
                ((RCLike.im c : ℝ) : 𝕂) * ((B a.val b.val : ℝ) : 𝕂))
              = (((RCLike.re c : ℝ) : 𝕂) - ((RCLike.im c : ℝ) : 𝕂) * (RCLike.I : 𝕂)) *
                  (((B a.val b.val : ℝ) : 𝕂) -
                    (RCLike.I : 𝕂) * ((B a.val ((RCLike.I : 𝕂) • b.val) : ℝ) : 𝕂)) +
                  (-1 - (RCLike.I : 𝕂) * (RCLike.I : 𝕂)) *
                    (((RCLike.im c : ℝ) : 𝕂) * ((B a.val ((RCLike.I : 𝕂) • b.val) : ℝ) : 𝕂)) := by
                ring
            _ = _ := by rw [hI_sq]; ring }
  let _ : NormedAddCommGroup (WithInvInner X) := core.toNormedAddCommGroup
  let _ : InnerProductSpace 𝕂 (WithInvInner X) := InnerProductSpace.ofCore core.toCore
  have : FiniteDimensional 𝕂 (WithInvInner X) :=
    Module.Finite.equiv (withInvInnerEquiv 𝕂 X)
  let b := stdOrthonormalBasis 𝕂 (WithInvInner X)
  have hfin : Module.finrank 𝕂 (WithInvInner X) = Module.finrank 𝕂 X :=
    (withInvInnerEquiv 𝕂 X).symm.finrank_eq
  let eFin : Fin (Module.finrank 𝕂 (WithInvInner X)) ≃ Fin (Module.finrank 𝕂 X) :=
    finCongr hfin
  let φ : X ≃ₗ[𝕂] EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 X)) :=
    (withInvInnerEquiv 𝕂 X).trans
      (b.repr.toLinearEquiv.trans ((EuclideanSpace.equiv (Fin (Module.finrank 𝕂 (WithInvInner X))) 𝕂).toLinearEquiv.trans
        ((LinearEquiv.funCongrLeft 𝕂 𝕂 eFin.symm).trans
          (EuclideanSpace.equiv (Fin (Module.finrank 𝕂 X)) 𝕂).symm.toLinearEquiv)))
  have hφ_norm_sq : ∀ x : X, ‖φ x‖ ^ 2 = B x x := by
    intro x
    have hcongr : ‖φ x‖ = ‖b.repr ⟨x⟩‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      exact Fintype.sum_equiv eFin.symm _ _ fun i => by rfl
    rw [hcongr, b.repr.norm_map]
    have hinner : RCLike.re ⟪(⟨x⟩ : WithInvInner X), (⟨x⟩ : WithInvInner X)⟫_𝕂 =
        ‖(⟨x⟩ : WithInvInner X)‖ ^ 2 :=
      inner_self_eq_norm_sq (⟨x⟩ : WithInvInner X)
    rw [← hinner]
    exact hH_re ⟨x⟩ ⟨x⟩
  refine ⟨φ, fun U x => ?_⟩
  have h1 : ‖φ (U x)‖ ^ 2 = ‖φ x‖ ^ 2 := by
    rw [hφ_norm_sq (U x), hφ_norm_sq x]
    exact hi (TruthMines.Core.Analysis.FiniteDimensionalIsometry.realIsometry U) x x
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

end HermitianModel

/-! ### Theorem 1: Upper bound `d_BM(X, ℓ_2^n) ≤ (1 - δ_X^2)^(-1/2)` -/

section Theorem1Bound

/-- Tangent inequality on the inner-sphere contact point: if `‖φ y‖ = m`, `‖x‖ = 1`, `‖y‖ = 1`,
and `m * ‖w‖ ≤ ‖φ w‖` for all `w`, then `Re ⟪φ x, φ y⟫ ≤ m^2`. -/
private lemma re_inner_le_min_sq {𝕂 X : Type*} [RCLike 𝕂]
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] {n : ℕ}
    (φ : X →ₗ[𝕂] EuclideanSpace 𝕂 (Fin n)) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ w : X, m * ‖w‖ ≤ ‖φ w‖)
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hφy : ‖φ y‖ = m) :
    RCLike.re ⟪φ x, φ y⟫_𝕂 ≤ m ^ 2 := by
  by_contra hlt
  push Not at hlt
  set d : ℝ := RCLike.re ⟪φ x, φ y⟫_𝕂 - m ^ 2
  have hd : 0 < d := by linarith
  set v : X := x - y
  set t : ℝ := d / (‖φ v‖ ^ 2 + 1)
  have ht_pos : 0 < t := div_pos hd (by positivity)
  have hre_yv : RCLike.re ⟪φ y, φ v⟫_𝕂 = d := by
    have hv : φ v = φ x - φ y := map_sub φ x y
    rw [hv, inner_sub_right, map_sub, inner_re_symm, inner_self_eq_norm_sq, hφy]
  have hnorm_sq : ‖φ (y - ((t : ℝ) : 𝕂) • v)‖ ^ 2 < m ^ 2 := by
    have hmap : φ (y - ((t : ℝ) : 𝕂) • v) = φ y - ((t : ℝ) : 𝕂) • φ v := by
      rw [map_sub, map_smul]
    rw [hmap, norm_sub_sq (𝕜 := 𝕂), hφy, inner_smul_right, RCLike.re_ofReal_mul, hre_yv,
      norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos, mul_pow]
    have h1 : t * ‖φ v‖ ^ 2 < d := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hnorm_lt : ‖φ (y - ((t : ℝ) : 𝕂) • v)‖ < m := by
    nlinarith [norm_nonneg (φ (y - ((t : ℝ) : 𝕂) • v))]
  have hw_lt : ‖y - ((t : ℝ) : 𝕂) • v‖ < 1 := by
    have h1 := hmin (y - ((t : ℝ) : 𝕂) • v)
    nlinarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hconv : y = (((1 + t)⁻¹ : ℝ) : 𝕂) • (y - ((t : ℝ) : 𝕂) • v) +
      (((t / (1 + t) : ℝ) : 𝕂)) • x := by
    have hcoef1 : (((1 + t)⁻¹ : ℝ) : 𝕂) * ((1 + t : ℝ) : 𝕂) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ h1t_pos.ne', RCLike.ofReal_one]
    have hcoef2 : (((t / (1 + t) : ℝ) : 𝕂)) = (((1 + t)⁻¹ : ℝ) : 𝕂) * ((t : ℝ) : 𝕂) := by
      rw [← RCLike.ofReal_mul, div_eq_inv_mul]
    rw [hcoef2]
    have hinner_eq : y - ((t : ℝ) : 𝕂) • v + ((t : ℝ) : 𝕂) • x = ((1 + t : ℝ) : 𝕂) • y := by
      dsimp only [v]
      rw [smul_sub, RCLike.ofReal_add, RCLike.ofReal_one, add_smul, one_smul]
      abel
    calc y = (1 : 𝕂) • y := (one_smul _ _).symm
      _ = ((((1 + t)⁻¹ : ℝ) : 𝕂) * ((1 + t : ℝ) : 𝕂)) • y := by rw [hcoef1]
      _ = (((1 + t)⁻¹ : ℝ) : 𝕂) • (((1 + t : ℝ) : 𝕂) • y) := by rw [mul_smul]
      _ = (((1 + t)⁻¹ : ℝ) : 𝕂) • (y - ((t : ℝ) : 𝕂) • v + ((t : ℝ) : 𝕂) • x) := by
          rw [hinner_eq]
      _ = (((1 + t)⁻¹ : ℝ) : 𝕂) • (y - ((t : ℝ) : 𝕂) • v) +
          (((1 + t)⁻¹ : ℝ) : 𝕂) • (((t : ℝ) : 𝕂) • x) := smul_add _ _ _
      _ = (((1 + t)⁻¹ : ℝ) : 𝕂) • (y - ((t : ℝ) : 𝕂) • v) +
          ((((1 + t)⁻¹ : ℝ) : 𝕂) * ((t : ℝ) : 𝕂)) • x := by rw [smul_smul]
  have htri : ‖y‖ < 1 := by
    calc ‖y‖ = ‖(((1 + t)⁻¹ : ℝ) : 𝕂) • (y - ((t : ℝ) : 𝕂) • v) +
            (((t / (1 + t) : ℝ) : 𝕂)) • x‖ := by rw [← hconv]
      _ ≤ ‖(((1 + t)⁻¹ : ℝ) : 𝕂) • (y - ((t : ℝ) : 𝕂) • v)‖ +
            ‖(((t / (1 + t) : ℝ) : 𝕂)) • x‖ := norm_add_le _ _
      _ = (1 + t)⁻¹ * ‖y - ((t : ℝ) : 𝕂) • v‖ + (t / (1 + t)) * ‖x‖ := by
            rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_pos (inv_pos.mpr h1t_pos), abs_of_pos (div_pos ht_pos h1t_pos)]
      _ < (1 + t)⁻¹ * 1 + (t / (1 + t)) * 1 := by
            rw [hx]
            nlinarith [inv_pos.mpr h1t_pos]
      _ = 1 := by field_simp [h1t_pos.ne']
  linarith

/-- **Theorem 1 (upper bound)**: If `X` is a nonzero finite-dimensional normed space over
`𝕂 ∈ {ℝ, ℂ}` with orbit defect `δ_X < 1`, then
`d_BM(X, ℓ_2^{dim X}) ≤ (1 - δ_X^2)^(-1/2)`. -/
theorem orbitDefect_banachMazur_bound_proof :
    Claim.orbitDefect_banachMazur_bound := by
  intro 𝕂 _ X _ _ _ _ hδ
  obtain ⟨φ, hφ_inv⟩ := exists_hermitian_euclidean_model 𝕂 X
  let φc : X ≃L[𝕂] EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 X)) :=
    φ.toContinuousLinearEquiv
  have : ProperSpace X := FiniteDimensional.proper 𝕂 X
  have hS_comp : IsCompact (Metric.sphere (0 : X) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : X) 1).Nonempty := exists_mem_sphere_of_nontrivial (𝕂 := 𝕂)
  have hcont : Continuous (fun z : X => ‖φc z‖) := φc.continuous.norm
  obtain ⟨x, hxS, hxMax⟩ := hS_comp.exists_isMaxOn hS_ne hcont.continuousOn
  obtain ⟨y₀, hy₀S, hy₀Min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  set M : ℝ := ‖φ x‖
  set m : ℝ := ‖φ y₀‖
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hxS
  have hy₀1 : ‖y₀‖ = 1 := by simpa [Metric.mem_sphere] using hy₀S
  have hm_pos : 0 < m := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have hy0 : y₀ = 0 := φ.injective (by simpa using h0)
    rw [hy0, norm_zero] at hy₀1
    norm_num at hy₀1
  have hm_le_M : m ≤ M := hy₀Min hxS
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hm_le_M
  have hmax : ∀ w : X, ‖φ w‖ ≤ M * ‖w‖ := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : X := ((‖w‖⁻¹ : ℝ) : 𝕂) • w
      have huS : u ∈ Metric.sphere (0 : X) 1 := by
        simp [u, norm_smul,
          inv_mul_cancel₀ hw_pos.ne']
      have h1 : ‖φ u‖ ≤ M := hxMax huS
      have h2 : ‖φ u‖ = ‖w‖⁻¹ * ‖φ w‖ := by
        simp [u, map_smul, norm_smul]
      rw [h2, inv_mul_le_iff₀ hw_pos] at h1
      linarith
  have hmin : ∀ w : X, m * ‖w‖ ≤ ‖φ w‖ := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : X := ((‖w‖⁻¹ : ℝ) : 𝕂) • w
      have huS : u ∈ Metric.sphere (0 : X) 1 := by
        simp [u, norm_smul,
          inv_mul_cancel₀ hw_pos.ne']
      have h1 : m ≤ ‖φ u‖ := hy₀Min huS
      have h2 : ‖φ u‖ = ‖w‖⁻¹ * ‖φ w‖ := by
        simp [u, map_smul, norm_smul]
      rw [h2, le_inv_mul_iff₀ hw_pos] at h1
      linarith
  have hφc_norm : ‖(φc : X →L[𝕂] EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 X)))‖ ≤ M :=
    ContinuousLinearMap.opNorm_le_bound _ hM_pos.le fun w => hmax w
  have hφc_symm_norm : ‖(φc.symm : EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 X)) →L[𝕂] X)‖ ≤ m⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm_pos.le) fun w => ?_
    have h1 := hmin (φc.symm w)
    have h2 : φ (φc.symm w) = w := φ.apply_symm_apply w
    rw [h2] at h1
    rw [← le_inv_mul_iff₀ hm_pos] at h1
    simpa [mul_comm] using h1
  have hbm_le : banachMazurDist 𝕂 X (EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 X))) ≤ M / m := by
    calc banachMazurDist 𝕂 X (EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 X)))
        ≤ ‖φc.toContinuousLinearMap‖ * ‖φc.symm.toContinuousLinearMap‖ := banachMazurDist_le φc
      _ ≤ M * m⁻¹ := mul_le_mul hφc_norm hφc_symm_norm (norm_nonneg _) hM_pos.le
      _ = M / m := div_eq_mul_inv M m
  set δ : ℝ := orbitDefect 𝕂 X
  have hδ_nn : 0 ≤ δ := orbitDefect_nonneg X
  have hsq : M ^ 2 - m ^ 2 ≤ M ^ 2 * δ ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hgap : orbitGap 𝕂 y₀ x ≤ δ := orbitGap_le_orbitDefect hy₀S hxS
    have hdiff_pos : 0 < (M ^ 2 - m ^ 2) - M ^ 2 * δ ^ 2 := by linarith
    set ε : ℝ := min 1 (((M ^ 2 - m ^ 2) - M ^ 2 * δ ^ 2) / (M ^ 2 * (2 * δ + 2)))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hdiff_pos (by positivity))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hlt_inf : orbitGap 𝕂 y₀ x < δ + ε := by linarith
    have hne_set : { r : ℝ | ∃ U : X ≃ₗᵢ[𝕂] X, r = ‖U y₀ - x‖ }.Nonempty :=
      ⟨_, LinearIsometryEquiv.refl 𝕂 X, rfl⟩
    obtain ⟨r, ⟨U, rfl⟩, hr_lt⟩ := (csInf_lt_iff (orbitGap_bddBelow y₀ x) hne_set).mp hlt_inf
    set y : X := U y₀
    have hy1 : ‖y‖ = 1 := by rw [U.norm_map, hy₀1]
    have hφy : ‖φ y‖ = m := hφ_inv U y₀
    have hre : RCLike.re ⟪φ x, φ y⟫_𝕂 ≤ m ^ 2 :=
      re_inner_le_min_sq φ.toLinearMap hm_pos hmin hx1 hy1 hφy
    have hdist : ‖x - y‖ ≤ δ + ε := by
      rw [norm_sub_rev]
      exact hr_lt.le
    have hineq : M ^ 2 - m ^ 2 ≤ M ^ 2 * (δ + ε) ^ 2 := by
      have hsub_sq : ‖φ x - φ y‖ ^ 2 = M ^ 2 + m ^ 2 - 2 * RCLike.re ⟪φ x, φ y⟫_𝕂 := by
        rw [norm_sub_sq (𝕜 := 𝕂), hφy]
        ring
      have h1 : M ^ 2 - m ^ 2 ≤ ‖φ x - φ y‖ ^ 2 := by linarith
      have h2 : ‖φ x - φ y‖ ≤ M * (δ + ε) := by
        calc ‖φ x - φ y‖ = ‖φ (x - y)‖ := by rw [map_sub]
          _ ≤ M * ‖x - y‖ := hmax (x - y)
          _ ≤ M * (δ + ε) := mul_le_mul_of_nonneg_left hdist hM_pos.le
      have h3 : ‖φ x - φ y‖ ^ 2 ≤ (M * (δ + ε)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith [show (M * (δ + ε)) ^ 2 = M ^ 2 * (δ + ε) ^ 2 by ring]
    have hε_bound : M ^ 2 * (2 * δ * ε + ε ^ 2) ≤ ((M ^ 2 - m ^ 2) - M ^ 2 * δ ^ 2) * (1 / 2) := by
      have hε2 : ε ≤ ((M ^ 2 - m ^ 2) - M ^ 2 * δ ^ 2) / (M ^ 2 * (2 * δ + 2)) := min_le_right _ _
      have hden_pos : 0 < M ^ 2 * (2 * δ + 2) := by positivity
      have hmul : ε * (M ^ 2 * (2 * δ + 2)) ≤ (M ^ 2 - m ^ 2) - M ^ 2 * δ ^ 2 :=
        (le_div_iff₀ hden_pos).mp hε2
      nlinarith [sq_nonneg M]
    nlinarith
  have h1_sub_pos : 0 < 1 - δ ^ 2 := by nlinarith
  have hMm_le : M / m ≤ (1 - δ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have hrhs_pos : 0 < (1 - δ ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1_sub_pos _
    have hrhs_sq : ((1 - δ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - δ ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1_sub_pos.le]
      norm_num
      exact Real.rpow_neg_one (1 - δ ^ 2)
    have hratio_sq : (M / m) ^ 2 ≤ (1 - δ ^ 2)⁻¹ := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hm_pos)]
      have hmul : M ^ 2 * (1 - δ ^ 2) ≤ m ^ 2 := by linarith
      have h1 := mul_le_mul_of_nonneg_right hmul (inv_pos.mpr h1_sub_pos).le
      rwa [mul_assoc, mul_inv_cancel₀ h1_sub_pos.ne', mul_one, mul_comm] at h1
    nlinarith [div_nonneg hM_pos.le hm_pos.le]
  exact hbm_le.trans hMm_le

end Theorem1Bound

/-! ### Theorem 1 sharpness: regular `(4j + 2)`-gon planes and real `ℓ_∞^n` cutoff -/

section Theorem1Sharp

/-- Angle `a_k = π / (4(k + 1) + 2) = π / (4k + 6)` for the regular `(4k + 6)`-gon. -/
private noncomputable def polyAngle (k : ℕ) : ℝ := Real.pi / (4 * (k + 1 : ℕ) + 2 : ℝ)

private lemma polyAngle_pos (k : ℕ) : 0 < polyAngle k :=
  div_pos Real.pi_pos (by positivity)

private lemma polyAngle_le_pi_div_six (k : ℕ) : polyAngle k ≤ Real.pi / 6 := by
  unfold polyAngle
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
  push_cast
  linarith

private lemma cos_polyAngle_pos (k : ℕ) : 0 < Real.cos (polyAngle k) := by
  apply Real.cos_pos_of_mem_Ioo
  have h1 := polyAngle_pos k
  have h2 := polyAngle_le_pi_div_six k
  constructor <;> linarith [Real.pi_pos]

private lemma sin_polyAngle_pos (k : ℕ) : 0 < Real.sin (polyAngle k) := by
  apply Real.sin_pos_of_pos_of_lt_pi (polyAngle_pos k)
  linarith [polyAngle_le_pi_div_six k, Real.pi_pos]

private lemma sin_polyAngle_lt_one (k : ℕ) : Real.sin (polyAngle k) < 1 := by
  have h := Real.sin_sq_add_cos_sq (polyAngle k)
  have hc := cos_polyAngle_pos k
  nlinarith

private lemma mul_polyAngle_eq_pi (k : ℕ) :
    (2 * (2 * k + 3 : ℕ) : ℝ) * polyAngle k = Real.pi := by
  unfold polyAngle
  have hden : (4 * (k + 1 : ℕ) + 2 : ℝ) = (2 * (2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
  have hne : (2 * (2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hden, mul_div_cancel₀ _ hne]

/-- The real normed plane whose closed unit ball is the regular `(4k + 6)`-gon of circumradius `1`
with a vertex at `(1, 0)`. -/
@[ext]
private structure PolygonPlane (k : ℕ) where
  fst : ℝ
  snd : ℝ

private instance (k : ℕ) : AddCommGroup (PolygonPlane k) where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n * a.fst, n * a.snd⟩
  zsmul n a := ⟨n * a.fst, n * a.snd⟩
  add_assoc a b c := PolygonPlane.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := PolygonPlane.ext (zero_add _) (zero_add _)
  add_zero a := PolygonPlane.ext (add_zero _) (add_zero _)
  nsmul_zero a := PolygonPlane.ext (by change ((0 : ℕ) : ℝ) * a.fst = 0; simp) (by change ((0 : ℕ) : ℝ) * a.snd = 0; simp)
  nsmul_succ n a := PolygonPlane.ext
    (by change ((n.succ : ℕ) : ℝ) * a.fst = (n : ℝ) * a.fst + a.fst; push_cast; ring)
    (by change ((n.succ : ℕ) : ℝ) * a.snd = (n : ℝ) * a.snd + a.snd; push_cast; ring)
  zsmul_zero' a := PolygonPlane.ext (by change ((0 : ℤ) : ℝ) * a.fst = 0; simp) (by change ((0 : ℤ) : ℝ) * a.snd = 0; simp)
  zsmul_succ' n a := PolygonPlane.ext
    (by change (((n.succ : ℕ) : ℤ) : ℝ) * a.fst = ((n : ℤ) : ℝ) * a.fst + a.fst; push_cast; ring)
    (by change (((n.succ : ℕ) : ℤ) : ℝ) * a.snd = ((n : ℤ) : ℝ) * a.snd + a.snd; push_cast; ring)
  zsmul_neg' n a := PolygonPlane.ext
    (by change ((Int.negSucc n : ℤ) : ℝ) * a.fst = -((((n.succ : ℕ) : ℤ) : ℝ) * a.fst); simp [Int.negSucc_eq]; ring)
    (by change ((Int.negSucc n : ℤ) : ℝ) * a.snd = -((((n.succ : ℕ) : ℤ) : ℝ) * a.snd); simp [Int.negSucc_eq]; ring)
  neg_add_cancel a := PolygonPlane.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := PolygonPlane.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := PolygonPlane.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private instance (k : ℕ) : Module ℝ (PolygonPlane k) where
  smul c a := ⟨c * a.fst, c * a.snd⟩
  one_smul _ := PolygonPlane.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := PolygonPlane.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := PolygonPlane.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := PolygonPlane.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := PolygonPlane.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := PolygonPlane.ext (zero_mul _) (zero_mul _)

/-- Support seminorm on the `m`-th pair of parallel edges of the regular `(4k + 6)`-gon. -/
private noncomputable def polySemi (k : ℕ) (m : Fin (2 * k + 3)) (z : PolygonPlane k) : ℝ :=
  |z.fst * Real.cos ((2 * m.1 + 1 : ℝ) * polyAngle k) +
    z.snd * Real.sin ((2 * m.1 + 1 : ℝ) * polyAngle k)|

private lemma polySemi_nonneg (k : ℕ) (m : Fin (2 * k + 3)) (z : PolygonPlane k) :
    0 ≤ polySemi k m z := abs_nonneg _

private lemma polySemi_zero (k : ℕ) (m : Fin (2 * k + 3)) : polySemi k m 0 = 0 := by
  change |(0 : ℝ) * _ + (0 : ℝ) * _| = 0; simp

private lemma polySemi_add_le (k : ℕ) (m : Fin (2 * k + 3)) (z w : PolygonPlane k) :
    polySemi k m (z + w) ≤ polySemi k m z + polySemi k m w := by
  have h : (z + w).fst * Real.cos ((2 * m.1 + 1 : ℝ) * polyAngle k) +
      (z + w).snd * Real.sin ((2 * m.1 + 1 : ℝ) * polyAngle k) =
      (z.fst * Real.cos ((2 * m.1 + 1 : ℝ) * polyAngle k) +
        z.snd * Real.sin ((2 * m.1 + 1 : ℝ) * polyAngle k)) +
      (w.fst * Real.cos ((2 * m.1 + 1 : ℝ) * polyAngle k) +
        w.snd * Real.sin ((2 * m.1 + 1 : ℝ) * polyAngle k)) := by
    change (z.fst + w.fst) * _ + (z.snd + w.snd) * _ = _; ring
  unfold polySemi
  rw [h]
  exact abs_add_le _ _

private lemma polySemi_smul (k : ℕ) (m : Fin (2 * k + 3)) (c : ℝ) (z : PolygonPlane k) :
    polySemi k m (c • z) = |c| * polySemi k m z := by
  unfold polySemi
  have h : (c • z).fst * Real.cos ((2 * m.1 + 1 : ℝ) * polyAngle k) +
      (c • z).snd * Real.sin ((2 * m.1 + 1 : ℝ) * polyAngle k) =
      c * (z.fst * Real.cos ((2 * m.1 + 1 : ℝ) * polyAngle k) +
        z.snd * Real.sin ((2 * m.1 + 1 : ℝ) * polyAngle k)) := by
    change (c * z.fst) * _ + (c * z.snd) * _ = _; ring
  rw [h, abs_mul]

private noncomputable def polyNorm (k : ℕ) (z : PolygonPlane k) : ℝ :=
  (Real.cos (polyAngle k))⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun m => polySemi k m z)

private lemma polyNorm_nonneg (k : ℕ) (z : PolygonPlane k) : 0 ≤ polyNorm k z := by
  unfold polyNorm
  refine mul_nonneg (inv_nonneg.mpr (cos_polyAngle_pos k).le) ?_
  let m0 : Fin (2 * k + 3) := ⟨0, by omega⟩
  have h0 : polySemi k m0 z ≤ Finset.univ.sup' Finset.univ_nonempty (fun m => polySemi k m z) :=
    Finset.le_sup' (fun m => polySemi k m z) (Finset.mem_univ m0)
  exact le_trans (polySemi_nonneg k m0 z) h0

private lemma polyNorm_zero (k : ℕ) : polyNorm k 0 = 0 := by
  unfold polyNorm
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun m => polySemi k m 0) = 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun m _ => by rw [polySemi_zero]
    · exact le_trans (by rw [polySemi_zero]) (Finset.le_sup' (fun m => polySemi k m 0) (Finset.mem_univ ⟨0, by omega⟩))
  rw [hsup, mul_zero]

private lemma polyNorm_eq_zero_iff (k : ℕ) (z : PolygonPlane k) :
    polyNorm k z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    unfold polyNorm at hz
    have hcos_inv : (Real.cos (polyAngle k))⁻¹ ≠ 0 := inv_ne_zero (cos_polyAngle_pos k).ne'
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun m => polySemi k m z) = 0 :=
      (mul_eq_zero.mp hz).resolve_left hcos_inv
    have hm0 : polySemi k ⟨0, by omega⟩ z = 0 :=
      le_antisymm (by rw [← hsup]; exact Finset.le_sup' (fun m => polySemi k m z) (Finset.mem_univ _)) (polySemi_nonneg _ _ _)
    have hm1 : polySemi k ⟨1, by omega⟩ z = 0 :=
      le_antisymm (by rw [← hsup]; exact Finset.le_sup' (fun m => polySemi k m z) (Finset.mem_univ _)) (polySemi_nonneg _ _ _)
    unfold polySemi at hm0 hm1
    rw [abs_eq_zero] at hm0 hm1
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Nat.cast_one, mul_one] at hm0 hm1
    set a := polyAngle k
    have h2a_pos : 0 < Real.sin (2 * a) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by linarith [polyAngle_pos k])
      linarith [polyAngle_le_pi_div_six k, Real.pi_pos]
    have hdet : Real.cos a * Real.sin ((2 + 1 : ℝ) * a) -
        Real.sin a * Real.cos ((2 + 1 : ℝ) * a) = Real.sin (2 * a) := by
      have hsub : (2 + 1 : ℝ) * a - a = 2 * a := by ring
      rw [← hsub, Real.sin_sub]
      ring
    have h1 : z.fst * Real.sin (2 * a) = 0 := by
      have := congrArg (· * Real.sin ((2 + 1 : ℝ) * a)) hm0
      have := congrArg (· * Real.sin a) hm1
      linear_combination Real.sin ((2 + 1 : ℝ) * a) * hm0 - Real.sin a * hm1 - z.fst * hdet
    have h2 : z.snd * Real.sin (2 * a) = 0 := by
      linear_combination Real.cos a * hm1 - Real.cos ((2 + 1 : ℝ) * a) * hm0 - z.snd * hdet
    have hxf : z.fst = 0 := (mul_eq_zero.mp h1).resolve_right h2a_pos.ne'
    have hxs : z.snd = 0 := (mul_eq_zero.mp h2).resolve_right h2a_pos.ne'
    exact PolygonPlane.ext hxf hxs
  · rintro rfl; exact polyNorm_zero k

private lemma polyNorm_add_le (k : ℕ) (z w : PolygonPlane k) :
    polyNorm k (z + w) ≤ polyNorm k z + polyNorm k w := by
  unfold polyNorm
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (cos_polyAngle_pos k).le)
  refine Finset.sup'_le _ _ fun m _ => ?_
  calc polySemi k m (z + w) ≤ polySemi k m z + polySemi k m w := polySemi_add_le k m z w
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun m => polySemi k m z) +
        Finset.univ.sup' Finset.univ_nonempty (fun m => polySemi k m w) :=
      add_le_add (Finset.le_sup' (fun m => polySemi k m z) (Finset.mem_univ m)) (Finset.le_sup' (fun m => polySemi k m w) (Finset.mem_univ m))

private lemma polyNorm_smul (k : ℕ) (c : ℝ) (z : PolygonPlane k) :
    polyNorm k (c • z) = |c| * polyNorm k z := by
  unfold polyNorm
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun m => polySemi k m (c • z)) =
      |c| * Finset.univ.sup' Finset.univ_nonempty (fun m => polySemi k m z) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun m _ => ?_
      rw [polySemi_smul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun m => polySemi k m z) (Finset.mem_univ m)) (abs_nonneg c)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp only [abs_zero, zero_mul, zero_smul]
        exact le_trans (by rw [polySemi_zero]) (Finset.le_sup' (fun m => polySemi k m 0) (Finset.mem_univ ⟨0, by omega⟩))
      · have hpos : 0 < |c| := abs_pos.mpr hc
        rw [← le_inv_mul_iff₀ hpos]
        refine Finset.sup'_le _ _ fun m _ => ?_
        rw [le_inv_mul_iff₀ hpos, ← polySemi_smul]
        exact Finset.le_sup' (fun m => polySemi k m (c • z)) (Finset.mem_univ m)
  rw [hsup]
  ring

private lemma polyNorm_neg (k : ℕ) (z : PolygonPlane k) : polyNorm k (-z) = polyNorm k z := by
  have h : -z = (-1 : ℝ) • z := by cases z; simp [Neg.neg, HSMul.hSMul, SMul.smul]
  rw [h, polyNorm_smul]
  simp

private noncomputable instance (k : ℕ) : NormedAddCommGroup (PolygonPlane k) :=
  { (inferInstance : AddCommGroup (PolygonPlane k)) with
    norm := polyNorm k
    dist := fun z w => polyNorm k (z - w)
    dist_self := fun z => by simp [polyNorm_zero]
    dist_comm := fun z w => by rw [← neg_sub, polyNorm_neg]
    dist_triangle := fun z w u => by
      have : z - u = (z - w) + (w - u) := by abel
      rw [this]
      exact polyNorm_add_le k _ _
    eq_of_dist_eq_zero := fun {z w} h => sub_eq_zero.mp ((polyNorm_eq_zero_iff k (z - w)).mp h)
    dist_eq := fun x y => by rw [show -x + y = -(x - y) by abel, polyNorm_neg] }

private noncomputable instance (k : ℕ) : NormedSpace ℝ (PolygonPlane k) :=
  { (inferInstance : Module ℝ (PolygonPlane k)) with
    norm_smul_le := fun c z => by
      change polyNorm k (c • z) ≤ |c| * polyNorm k z
      rw [polyNorm_smul] }

private def polygonPlaneEquivProd (k : ℕ) : PolygonPlane k ≃ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.fst, z.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance (k : ℕ) : FiniteDimensional ℝ (PolygonPlane k) :=
  Module.Finite.equiv (polygonPlaneEquivProd k).symm

private instance (k : ℕ) : Nontrivial (PolygonPlane k) :=
  ⟨⟨⟨1, 0⟩, ⟨0, 0⟩, fun h => by have h1 := congrArg PolygonPlane.fst h; norm_num at h1⟩⟩

private lemma polygonPlane_finrank (k : ℕ) : Module.finrank ℝ (PolygonPlane k) = 2 := by
  rw [(polygonPlaneEquivProd k).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Integer multiple of `π` shifts `(cos, sin)` by a common sign `±1`. -/
private lemma abs_cos_sin_add_int_mul_pi (x y θ : ℝ) (q : ℤ) :
    |x * Real.cos (θ + q * Real.pi) + y * Real.sin (θ + q * Real.pi)| =
      |x * Real.cos θ + y * Real.sin θ| := by
  rw [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  have h : x * ((-1 : ℝ) ^ q * Real.cos θ) + y * ((-1 : ℝ) ^ q * Real.sin θ) =
      ((-1 : ℝ) ^ q) * (x * Real.cos θ + y * Real.sin θ) := by ring
  rw [h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- Rotation by `2 r a_k` on `PolygonPlane k`, a linear isometry. -/
private noncomputable def polyRot (k : ℕ) (r : ℤ) : PolygonPlane k ≃ₗᵢ[ℝ] PolygonPlane k :=
  let θ : ℝ := 2 * (r : ℝ) * polyAngle k
  let e : PolygonPlane k ≃ₗ[ℝ] PolygonPlane k :=
    { toFun := fun z => ⟨z.fst * Real.cos θ - z.snd * Real.sin θ,
        z.fst * Real.sin θ + z.snd * Real.cos θ⟩
      invFun := fun z => ⟨z.fst * Real.cos θ + z.snd * Real.sin θ,
        -z.fst * Real.sin θ + z.snd * Real.cos θ⟩
      left_inv := fun z => by
        cases z with | mk x y =>
        have hsc := Real.sin_sq_add_cos_sq θ
        apply PolygonPlane.ext
        · dsimp; linear_combination x * hsc
        · dsimp; linear_combination y * hsc
      right_inv := fun z => by
        cases z with | mk x y =>
        have hsc := Real.sin_sq_add_cos_sq θ
        apply PolygonPlane.ext
        · dsimp; linear_combination x * hsc
        · dsimp; linear_combination y * hsc
      map_add' := fun a b => by
        cases a; cases b
        change PolygonPlane.mk ((_ + _) * _ - (_ + _) * _) ((_ + _) * _ + (_ + _) * _) =
          PolygonPlane.mk (_ + _) (_ + _)
        congr 1 <;> ring
      map_smul' := fun c a => by
        cases a
        change PolygonPlane.mk ((c * _) * _ - (c * _) * _) ((c * _) * _ + (c * _) * _) =
          PolygonPlane.mk (c * _) (c * _)
        congr 1 <;> ring }
  { e with
    norm_map' := fun z => by
      change polyNorm k (e z) = polyNorm k z
      unfold polyNorm
      congr 1
      let N : ℕ := 2 * k + 3
      have hN_posZ : (0 : ℤ) < (N : ℤ) := by omega
      have hstep : ∀ m : Fin N,
          polySemi k m (e z) =
            polySemi k ⟨Int.toNat (((m.1 : ℤ) - r) % (N : ℤ)), by
              have hmod := Int.emod_lt_of_pos ((m.1 : ℤ) - r) hN_posZ
              have hnn := Int.emod_nonneg ((m.1 : ℤ) - r) hN_posZ.ne'
              omega⟩ z := by
        intro m
        set m' : ℕ := Int.toNat (((m.1 : ℤ) - r) % (N : ℤ))
        set q : ℤ := ((m.1 : ℤ) - r) / (N : ℤ)
        have hnn : 0 ≤ ((m.1 : ℤ) - r) % (N : ℤ) :=
          Int.emod_nonneg _ hN_posZ.ne'
        have hm'_eq : (m' : ℤ) = ((m.1 : ℤ) - r) % (N : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv : (m.1 : ℤ) - r = (N : ℤ) * q + (m' : ℤ) := by
          rw [hm'_eq, Int.mul_ediv_add_emod]
        have hangle : ((2 * m.1 + 1 : ℝ) * polyAngle k) - θ =
            (2 * m' + 1 : ℝ) * polyAngle k + (q : ℝ) * Real.pi := by
          have h1 : (2 * (m.1 : ℝ) + 1) - 2 * (r : ℝ) =
              (2 * (m' : ℝ) + 1) + (q : ℝ) * (2 * (N : ℝ)) := by
            have hdivR : (m.1 : ℝ) - (r : ℝ) = (N : ℝ) * (q : ℝ) + (m' : ℝ) := by
              exact_mod_cast hdiv
            linarith
          have hpi : (2 * (N : ℝ)) * polyAngle k = Real.pi := by
            simpa [N] using mul_polyAngle_eq_pi k
          calc ((2 * m.1 + 1 : ℝ) * polyAngle k) - θ
              = ((2 * (m.1 : ℝ) + 1) - 2 * (r : ℝ)) * polyAngle k := by dsimp [θ]; ring
            _ = ((2 * (m' : ℝ) + 1) + (q : ℝ) * (2 * (N : ℝ))) * polyAngle k := by rw [h1]
            _ = (2 * (m' : ℝ) + 1) * polyAngle k + (q : ℝ) * ((2 * (N : ℝ)) * polyAngle k) := by
                ring
            _ = (2 * m' + 1 : ℝ) * polyAngle k + (q : ℝ) * Real.pi := by rw [hpi]
        unfold polySemi
        have htrig : (e z).fst * Real.cos ((2 * m.1 + 1 : ℝ) * polyAngle k) +
            (e z).snd * Real.sin ((2 * m.1 + 1 : ℝ) * polyAngle k) =
            z.fst * Real.cos (((2 * m.1 + 1 : ℝ) * polyAngle k) - θ) +
            z.snd * Real.sin (((2 * m.1 + 1 : ℝ) * polyAngle k) - θ) := by
          change (z.fst * Real.cos θ - z.snd * Real.sin θ) * Real.cos ((2 * m.1 + 1 : ℝ) * polyAngle k) +
            (z.fst * Real.sin θ + z.snd * Real.cos θ) * Real.sin ((2 * m.1 + 1 : ℝ) * polyAngle k) = _
          rw [Real.cos_sub, Real.sin_sub]
          ring
        rw [htrig, hangle]
        exact abs_cos_sin_add_int_mul_pi z.fst z.snd ((2 * m' + 1 : ℝ) * polyAngle k) q
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun m _ => ?_
        rw [hstep m]
        exact Finset.le_sup' (fun m => polySemi k m z) (Finset.mem_univ _)
      · refine Finset.sup'_le _ _ fun m₀ _ => ?_
        let m : Fin N := ⟨Int.toNat (((m₀.1 : ℤ) + r) % (N : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((m₀.1 : ℤ) + r) hN_posZ
          have hnn := Int.emod_nonneg ((m₀.1 : ℤ) + r) hN_posZ.ne'
          omega⟩
        have hm_back : Int.toNat (((m.1 : ℤ) - r) % (N : ℤ)) = m₀.1 := by
          have hnn : 0 ≤ ((m₀.1 : ℤ) + r) % (N : ℤ) :=
            Int.emod_nonneg _ hN_posZ.ne'
          have hm_val : (m.1 : ℤ) = ((m₀.1 : ℤ) + r) % (N : ℤ) := Int.toNat_of_nonneg hnn
          have hmod_eq : ((m.1 : ℤ) - r) % (N : ℤ) = (m₀.1 : ℤ) := by
            rw [hm_val, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right]
            exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast m₀.2)
          rw [hmod_eq]
          exact Int.toNat_natCast m₀.1
        have hstep_m := hstep m
        have hfin_eq : (⟨Int.toNat (((m.1 : ℤ) - r) % (N : ℤ)), by
            have hmod := Int.emod_lt_of_pos ((m.1 : ℤ) - r) hN_posZ
            have hnn := Int.emod_nonneg ((m.1 : ℤ) - r) hN_posZ.ne'
            omega⟩ : Fin N) = m₀ := Fin.ext hm_back
        rw [hfin_eq] at hstep_m
        rw [← hstep_m]
        exact Finset.le_sup' (fun m => polySemi k m (e z)) (Finset.mem_univ m) }

/-- Reflection across the horizontal axis on `PolygonPlane k`, a linear isometry. -/
private noncomputable def polyRefl (k : ℕ) : PolygonPlane k ≃ₗᵢ[ℝ] PolygonPlane k where
  toFun z := ⟨z.fst, -z.snd⟩
  invFun z := ⟨z.fst, -z.snd⟩
  left_inv z := by cases z; simp
  right_inv z := by cases z; simp
  map_add' a b := by
    cases a; cases b
    change PolygonPlane.mk (_ + _) (-(_ + _)) = PolygonPlane.mk (_ + _) (_ + _)
    congr 1; ring
  map_smul' c a := by
    cases a
    change PolygonPlane.mk (c * _) (-(c * _)) = PolygonPlane.mk (c * _) (c * _)
    congr 1; ring
  norm_map' z := by
    change polyNorm k ⟨z.fst, -z.snd⟩ = polyNorm k z
    unfold polyNorm
    congr 1
    have hrev : ∀ m : Fin (2 * k + 3),
        polySemi k m ⟨z.fst, -z.snd⟩ = polySemi k m.rev z := by
      intro m
      unfold polySemi
      have hangle : (2 * (m.rev.1 : ℝ) + 1) * polyAngle k =
          Real.pi - (2 * (m.1 : ℝ) + 1) * polyAngle k := by
        have hrev_val : m.rev.1 + m.1 = 2 * k + 2 := by
          simp [Fin.val_rev]; omega
        have hsum : (2 * (m.rev.1 : ℝ) + 1) + (2 * (m.1 : ℝ) + 1) =
            (2 * (2 * k + 3 : ℕ) : ℝ) := by
          have : (m.rev.1 : ℝ) + (m.1 : ℝ) = (2 * k + 2 : ℝ) := by exact_mod_cast hrev_val
          push_cast; linarith
        have hpi := mul_polyAngle_eq_pi k
        linarith [show ((2 * (m.rev.1 : ℝ) + 1) + (2 * (m.1 : ℝ) + 1)) * polyAngle k =
          Real.pi by rw [hsum, hpi]]
      rw [hangle, Real.cos_pi_sub, Real.sin_pi_sub]
      rw [show z.fst * -Real.cos ((2 * (m.1 : ℝ) + 1) * polyAngle k) +
          z.snd * Real.sin ((2 * (m.1 : ℝ) + 1) * polyAngle k) =
          -(z.fst * Real.cos ((2 * (m.1 : ℝ) + 1) * polyAngle k) +
            (-z.snd) * Real.sin ((2 * (m.1 : ℝ) + 1) * polyAngle k)) by ring, abs_neg]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun m _ => ?_
      rw [hrev m]
      exact Finset.le_sup' (fun m => polySemi k m z) (Finset.mem_univ m.rev)
    · refine Finset.sup'_le _ _ fun m _ => ?_
      have h := hrev m.rev
      rw [Fin.rev_rev] at h
      rw [← h]
      exact Finset.le_sup' (fun m => polySemi k m ⟨z.fst, -z.snd⟩) (Finset.mem_univ m.rev)

/-- For a vector at polar angle `φ ∈ [0, a_k]`, the `m = 0` strip realizes the polygon norm. -/
private lemma polyNorm_polar_sector (k : ℕ) {r φ : ℝ} (hr : 0 ≤ r)
    (hφ0 : 0 ≤ φ) (hφa : φ ≤ polyAngle k) :
    ‖(⟨r * Real.cos φ, r * Real.sin φ⟩ : PolygonPlane k)‖ =
      (Real.cos (polyAngle k))⁻¹ * (r * Real.cos (polyAngle k - φ)) := by
  change polyNorm k _ = _
  unfold polyNorm
  congr 1
  set a := polyAngle k
  have ha_pos : 0 < a := polyAngle_pos k
  have ha_le : a ≤ Real.pi / 6 := polyAngle_le_pi_div_six k
  have hpi : (2 * (2 * k + 3 : ℕ) : ℝ) * a = Real.pi := mul_polyAngle_eq_pi k
  have hsemi_eq : ∀ m : Fin (2 * k + 3),
      polySemi k m ⟨r * Real.cos φ, r * Real.sin φ⟩ =
        r * |Real.cos ((2 * m.1 + 1 : ℝ) * a - φ)| := by
    intro m
    unfold polySemi
    have h : r * Real.cos φ * Real.cos ((2 * m.1 + 1 : ℝ) * a) +
        r * Real.sin φ * Real.sin ((2 * m.1 + 1 : ℝ) * a) =
        r * Real.cos ((2 * m.1 + 1 : ℝ) * a - φ) := by
      rw [Real.cos_sub]; ring
    rw [h, abs_mul, abs_of_nonneg hr]
  have h0_pos : 0 ≤ Real.cos (a - φ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun m _ => ?_
    rw [hsemi_eq m]
    refine mul_le_mul_of_nonneg_left ?_ hr
    by_cases hm0 : m.1 = 0
    · simp only [hm0, Nat.cast_zero, mul_zero, zero_add, one_mul, abs_of_nonneg h0_pos, le_refl]
    · set ψ : ℝ := (2 * m.1 + 1 : ℝ) * a - φ
      have hψ_lo : 2 * a ≤ ψ := by
        have hm1 : (1 : ℝ) ≤ m.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
        dsimp only [ψ]; nlinarith
      have hψ_hi : ψ ≤ Real.pi - a := by
        have hm_hi : (m.1 : ℝ) ≤ 2 * k + 2 := by
          have : m.1 ≤ 2 * k + 2 := by omega
          exact_mod_cast this
        have hpi' : (4 * k + 6 : ℝ) * a = Real.pi := by
          have : (2 * (2 * k + 3 : ℕ) : ℝ) = (4 * k + 6 : ℝ) := by push_cast; ring
          rwa [← this]
        dsimp only [ψ]; nlinarith
      rcases le_total ψ (Real.pi / 2) with hle | hge
      · rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith)
      · have hpi_sub : Real.pi - ψ ∈ Set.Icc (a - φ) (Real.pi / 2) := by
          constructor <;> linarith
        rw [← abs_neg, ← Real.cos_pi_sub ψ,
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi_sub.2⟩)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          hpi_sub.1
  · have h0 := hsemi_eq ⟨0, by omega⟩
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, abs_of_nonneg h0_pos] at h0
    rw [← h0]
    exact Finset.le_sup' (f := fun m : Fin (2 * k + 3) => polySemi k m ⟨r * Real.cos φ, r * Real.sin φ⟩) (s := Finset.univ) (b := ⟨0, by omega⟩) (Finset.mem_univ _)

/-- Norm of the vertex `(1, 0)` is `1`. -/
private lemma polyNorm_vertex (k : ℕ) : ‖(⟨1, 0⟩ : PolygonPlane k)‖ = 1 := by
  have h := polyNorm_polar_sector k zero_le_one le_rfl (polyAngle_pos k).le
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, one_mul] at h
  rw [h, inv_mul_cancel₀ (cos_polyAngle_pos k).ne']

/-- Norm of the edge midpoint `(cos^2 a, cos a sin a)` is `1`. -/
private lemma polyNorm_midpoint (k : ℕ) :
    ‖(⟨Real.cos (polyAngle k) * Real.cos (polyAngle k),
      Real.cos (polyAngle k) * Real.sin (polyAngle k)⟩ : PolygonPlane k)‖ = 1 := by
  have h := polyNorm_polar_sector k (cos_polyAngle_pos k).le (polyAngle_pos k).le le_rfl
  rw [sub_self, Real.cos_zero, mul_one, inv_mul_cancel₀ (cos_polyAngle_pos k).ne'] at h
  exact h

/-- Every unit vector of `PolygonPlane k` can be moved by a dihedral isometry onto the
half-edge `[v₀, m₀]`. -/
private lemma exists_isometry_to_half_edge (k : ℕ) {z : PolygonPlane k} (hz : ‖z‖ = 1) :
    ∃ (U : PolygonPlane k ≃ₗᵢ[ℝ] PolygonPlane k) (t : ℝ),
      0 ≤ t ∧ t ≤ 1 ∧
      U z = (1 - t) • (⟨1, 0⟩ : PolygonPlane k) +
        t • (⟨Real.cos (polyAngle k) * Real.cos (polyAngle k),
          Real.cos (polyAngle k) * Real.sin (polyAngle k)⟩ : PolygonPlane k) := by
  set a := polyAngle k
  have ha_pos : 0 < a := polyAngle_pos k
  let w : ℂ := ⟨z.fst, z.snd⟩
  set r : ℝ := ‖w‖
  set θ : ℝ := Complex.arg w
  have hr_nn : 0 ≤ r := norm_nonneg w
  have hz_re : z.fst = r * Real.cos θ := by
    exact (Complex.norm_mul_cos_arg w).symm
  have hz_im : z.snd = r * Real.sin θ := by
    exact (Complex.norm_mul_sin_arg w).symm
  set m_int : ℤ := round (θ / (2 * a))
  have hround : |θ / (2 * a) - (m_int : ℝ)| ≤ 1 / 2 := abs_sub_round _
  set φ : ℝ := θ - 2 * (m_int : ℝ) * a
  have hφ_abs : |φ| ≤ a := by
    have h2a_pos : 0 < 2 * a := by positivity
    have hmul : |(θ / (2 * a) - (m_int : ℝ)) * (2 * a)| ≤ a := by
      rw [abs_mul, abs_of_pos h2a_pos]
      linarith [mul_le_mul_of_nonneg_right hround h2a_pos.le]
    have heq : (θ / (2 * a) - (m_int : ℝ)) * (2 * a) = φ := by
      dsimp only [φ]; field_simp [h2a_pos.ne']
    rwa [heq] at hmul
  have hrot_eq : polyRot k (-m_int) z = ⟨r * Real.cos φ, r * Real.sin φ⟩ := by
    dsimp only [polyRot]
    change PolygonPlane.mk
      (z.fst * Real.cos (2 * ((-m_int : ℤ) : ℝ) * a) - z.snd * Real.sin (2 * ((-m_int : ℤ) : ℝ) * a))
      (z.fst * Real.sin (2 * ((-m_int : ℤ) : ℝ) * a) + z.snd * Real.cos (2 * ((-m_int : ℤ) : ℝ) * a))
      = ⟨r * Real.cos φ, r * Real.sin φ⟩
    rw [hz_re, hz_im]
    have hneg : 2 * ((-m_int : ℤ) : ℝ) * a = -(2 * (m_int : ℝ) * a) := by push_cast; ring
    rw [hneg, Real.cos_neg, Real.sin_neg]
    congr 1
    · rw [show φ = θ - 2 * (m_int : ℝ) * a from rfl, Real.cos_sub]; ring
    · rw [show φ = θ - 2 * (m_int : ℝ) * a from rfl, Real.sin_sub]; ring
  obtain ⟨U, ψ, hψ0, hψa, hUz⟩ :
      ∃ (U : PolygonPlane k ≃ₗᵢ[ℝ] PolygonPlane k) (ψ : ℝ),
        0 ≤ ψ ∧ ψ ≤ a ∧ U z = ⟨r * Real.cos ψ, r * Real.sin ψ⟩ := by
    rcases le_total 0 φ with hφ0 | hφ0
    · exact ⟨polyRot k (-m_int), φ, hφ0, (abs_le.mp hφ_abs).2, hrot_eq⟩
    · refine ⟨(polyRot k (-m_int)).trans (polyRefl k), -φ, by linarith,
        by linarith [(abs_le.mp hφ_abs).1], ?_⟩
      simp only [LinearIsometryEquiv.trans_apply, hrot_eq]
      change PolygonPlane.mk (r * Real.cos φ) (-(r * Real.sin φ)) =
        ⟨r * Real.cos (-φ), r * Real.sin (-φ)⟩
      rw [Real.cos_neg, Real.sin_neg]
      congr 1; ring
  have hUz_norm : ‖U z‖ = 1 := by rw [U.norm_map, hz]
  rw [hUz, polyNorm_polar_sector k hr_nn hψ0 hψa] at hUz_norm
  have hcos_a : 0 < Real.cos a := cos_polyAngle_pos k
  have hsin_a : 0 < Real.sin a := sin_polyAngle_pos k
  have hr_cos : r * Real.cos (a - ψ) = Real.cos a := by
    have := congrArg (Real.cos a * ·) hUz_norm
    rwa [← mul_assoc, mul_inv_cancel₀ hcos_a.ne', one_mul, mul_one] at this
  set t : ℝ := r * Real.sin ψ / (Real.cos a * Real.sin a)
  have hsin_ψ_nn : 0 ≤ Real.sin ψ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [polyAngle_le_pi_div_six k, Real.pi_pos])
  have hsin_diff_nn : 0 ≤ Real.sin (a - ψ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [polyAngle_le_pi_div_six k, Real.pi_pos])
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hr_nn hsin_ψ_nn) (mul_pos hcos_a hsin_a).le
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one (mul_pos hcos_a hsin_a)]
    have htrig : Real.cos (a - ψ) * Real.sin a - Real.sin ψ =
        Real.cos a * Real.sin (a - ψ) := by
      rw [Real.cos_sub, Real.sin_sub]
      have hsc := Real.sin_sq_add_cos_sq a
      nlinarith
    have h1 : Real.cos a * Real.sin a - r * Real.sin ψ =
        r * (Real.cos a * Real.sin (a - ψ)) := by
      linear_combination r * htrig - Real.sin a * hr_cos
    have h2 : 0 ≤ r * (Real.cos a * Real.sin (a - ψ)) :=
      mul_nonneg hr_nn (mul_nonneg hcos_a.le hsin_diff_nn)
    linarith
  refine ⟨U, t, ht0, ht1, ?_⟩
  rw [hUz]
  have hsin_eq : t * (Real.cos a * Real.sin a) = r * Real.sin ψ :=
    div_mul_cancel₀ _ (mul_pos hcos_a hsin_a).ne'
  have hcos_eq : (1 - t) * 1 + t * (Real.cos a * Real.cos a) = r * Real.cos ψ := by
    have hsc := Real.sin_sq_add_cos_sq a
    have hexp : r * Real.cos ψ * Real.cos a + r * Real.sin ψ * Real.sin a = Real.cos a := by
      conv_rhs => rw [← hr_cos]
      rw [Real.cos_sub]; ring
    have hmul : ((1 - t) * 1 + t * (Real.cos a * Real.cos a)) * Real.cos a =
        r * Real.cos ψ * Real.cos a := by
      linear_combination -Real.sin a * hsin_eq - hexp + t * Real.cos a * hsc
    exact mul_right_cancel₀ hcos_a.ne' hmul
  change PolygonPlane.mk (r * Real.cos ψ) (r * Real.sin ψ) =
    PolygonPlane.mk ((1 - t) * 1 + t * (Real.cos a * Real.cos a))
      ((1 - t) * 0 + t * (Real.cos a * Real.sin a))
  congr 1
  · exact hcos_eq.symm
  · linarith

/-- Upper bound `orbitDefect ℝ (PolygonPlane k) ≤ sin a_k`. -/
private lemma polygonPlane_orbitDefect_le (k : ℕ) :
    orbitDefect ℝ (PolygonPlane k) ≤ Real.sin (polyAngle k) := by
  set a := polyAngle k
  set v₀ : PolygonPlane k := ⟨1, 0⟩
  set m₀ : PolygonPlane k := ⟨Real.cos a * Real.cos a, Real.cos a * Real.sin a⟩
  have hhalf_norm : ‖m₀ - v₀‖ = Real.sin a := by
    have hrot : polyRot k (k + 2 : ℤ) v₀ = ⟨-Real.sin a, Real.cos a⟩ := by
      dsimp only [polyRot, v₀]
      have hangle : 2 * ((k + 2 : ℤ) : ℝ) * a = a + Real.pi / 2 := by
        have hpi := mul_polyAngle_eq_pi k
        have h1 : (2 * ((k + 2 : ℤ) : ℝ)) * a = a + ((2 * k + 3 : ℕ) : ℝ) * a := by
          push_cast; ring
        have h2 : ((2 * k + 3 : ℕ) : ℝ) * a = Real.pi / 2 := by
          have : (2 * (2 * k + 3 : ℕ) : ℝ) * a = 2 * (((2 * k + 3 : ℕ) : ℝ) * a) := by
            push_cast; ring
          linarith
        linarith
      change PolygonPlane.mk
        (1 * Real.cos (2 * ((k + 2 : ℤ) : ℝ) * a) - 0 * Real.sin _)
        (1 * Real.sin (2 * ((k + 2 : ℤ) : ℝ) * a) + 0 * Real.cos _) = _
      rw [hangle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      congr 1 <;> ring
    have hdir_norm : ‖(⟨-Real.sin a, Real.cos a⟩ : PolygonPlane k)‖ = 1 := by
      rw [← hrot, (polyRot k (k + 2 : ℤ)).norm_map, polyNorm_vertex]
    have hdiff : m₀ - v₀ = Real.sin a • (⟨-Real.sin a, Real.cos a⟩ : PolygonPlane k) := by
      have hsc := Real.sin_sq_add_cos_sq a
      change PolygonPlane.mk (Real.cos a * Real.cos a - 1) (Real.cos a * Real.sin a - 0) =
        PolygonPlane.mk (Real.sin a * (-Real.sin a)) (Real.sin a * Real.cos a)
      congr 1 <;> nlinarith
    rw [hdiff, norm_smul, Real.norm_of_nonneg (sin_polyAngle_pos k).le, hdir_norm, mul_one]
  refine orbitDefect_le (sin_polyAngle_pos k).le fun x hx y hy => ?_
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  obtain ⟨U₁, t₁, ht₁0, ht₁1, hU₁⟩ := exists_isometry_to_half_edge k hx1
  obtain ⟨U₂, t₂, ht₂0, ht₂1, hU₂⟩ := exists_isometry_to_half_edge k hy1
  let U : PolygonPlane k ≃ₗᵢ[ℝ] PolygonPlane k := U₁.trans U₂.symm
  calc orbitGap ℝ x y ≤ ‖U x - y‖ := orbitGap_le U
    _ = ‖U₂ (U x - y)‖ := (U₂.norm_map _).symm
    _ = ‖U₁ x - U₂ y‖ := by simp [U]
    _ = ‖(t₁ - t₂) • (m₀ - v₀)‖ := by
        rw [hU₁, hU₂]
        congr 1
        apply PolygonPlane.ext
        · change ((1 - t₁) * 1 + t₁ * (Real.cos a * Real.cos a)) -
              ((1 - t₂) * 1 + t₂ * (Real.cos a * Real.cos a)) =
              (t₁ - t₂) * (Real.cos a * Real.cos a - 1)
          ring
        · change ((1 - t₁) * 0 + t₁ * (Real.cos a * Real.sin a)) -
              ((1 - t₂) * 0 + t₂ * (Real.cos a * Real.sin a)) =
              (t₁ - t₂) * (Real.cos a * Real.sin a - 0)
          ring
    _ = |t₁ - t₂| * Real.sin a := by rw [norm_smul, Real.norm_eq_abs, hhalf_norm]
    _ ≤ 1 * Real.sin a := mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith, by linarith⟩) (sin_polyAngle_pos k).le
    _ = Real.sin a := one_mul _

/-- Roots-of-unity trigonometric sums for `N = 2k + 3 ≥ 3`. -/
private lemma sum_cos_sin_double_polyAngle (k : ℕ) :
    (∑ r : Fin (2 * k + 3), Real.cos (2 * (2 * (r.1 : ℝ) * polyAngle k)) = 0) ∧
    (∑ r : Fin (2 * k + 3), Real.sin (2 * (2 * (r.1 : ℝ) * polyAngle k)) = 0) := by
  set N : ℕ := 2 * k + 3
  set θ : ℝ := 2 * Real.pi / (N : ℝ)
  set ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have him := congrArg Complex.im hn
    have hlhs : (Complex.I * (θ : ℂ)).im = θ := by simp [Complex.mul_im]
    have hrhs : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      have : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_im]; simp
    rw [hlhs, hrhs] at him
    have hinv : (1 : ℝ) = (n : ℝ) * (N : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hN : (N : ℝ) ≠ 0 := by positivity
      have := congrArg (· * (N : ℝ) / (2 * Real.pi)) him
      dsimp only [θ] at this
      field_simp [h2pi, hN] at this
      linarith
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith
    · norm_num at hinv
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
  have hζ_pow : ζ ^ N = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hN : (N : ℝ) ≠ 0 := by positivity
    have hNθ : (N : ℝ) * θ = 2 * Real.pi := by dsimp only [θ]; field_simp [hN]
    have harg : (N : ℂ) * (Complex.I * (θ : ℂ)) = 2 * Real.pi * Complex.I := by
      calc (N : ℂ) * (Complex.I * (θ : ℂ))
          = (((N : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by rw [hNθ]
        _ = 2 * Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hgeom : ∑ r : Fin N, ζ ^ r.1 = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => ζ ^ r)]
    have h1 := geom_sum_mul ζ N
    rw [hζ_pow, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hterm : ∀ r : Fin N,
      ζ ^ r.1 = ((Real.cos (2 * (2 * (r.1 : ℝ) * polyAngle k)) : ℝ) : ℂ) +
        ((Real.sin (2 * (2 * (r.1 : ℝ) * polyAngle k)) : ℝ) : ℂ) * Complex.I := by
    intro r
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hangle : (r.1 : ℝ) * θ = 2 * (2 * (r.1 : ℝ) * polyAngle k) := by
      have hpi : 2 * (N : ℝ) * polyAngle k = Real.pi := by
        simpa [N] using mul_polyAngle_eq_pi k
      have hN : (N : ℝ) ≠ 0 := by positivity
      dsimp only [θ]
      rw [← hpi]
      field_simp [hN]
    have harg : (r.1 : ℂ) * (Complex.I * (θ : ℂ)) =
        ((2 * (2 * (r.1 : ℝ) * polyAngle k) : ℝ) : ℂ) * Complex.I := by
      calc (r.1 : ℂ) * (Complex.I * (θ : ℂ))
          = (((r.1 : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = ((2 * (2 * (r.1 : ℝ) * polyAngle k) : ℝ) : ℂ) * Complex.I := by rw [hangle]
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsum_eq : ∑ r : Fin N,
      (((Real.cos (2 * (2 * (r.1 : ℝ) * polyAngle k)) : ℝ) : ℂ) +
        ((Real.sin (2 * (2 * (r.1 : ℝ) * polyAngle k)) : ℝ) : ℂ) * Complex.I) = 0 := by
    simpa only [hterm] using hgeom
  constructor
  · have hre := congrArg Complex.re hsum_eq
    rw [Complex.re_sum] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.zero_re] at hre
    exact hre
  · have him := congrArg Complex.im hsum_eq
    rw [Complex.im_sum] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    exact him

/-- Lower bound `d_BM(PolygonPlane k, ℓ_2^2) ≥ (cos a_k)⁻¹`. -/
private lemma polygonPlane_banachMazur_ge (k : ℕ) :
    (Real.cos (polyAngle k))⁻¹ ≤
      banachMazurDist ℝ (PolygonPlane k) (EuclideanSpace ℝ (Fin 2)) := by
  set a := polyAngle k
  set N : ℕ := 2 * k + 3
  have hne : Nonempty (PolygonPlane k ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨((polygonPlaneEquivProd k).trans
      ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv)).toContinuousLinearEquiv⟩
  refine le_banachMazurDist hne fun T => ?_
  set A : ℝ := ‖T.toContinuousLinearMap‖
  set B : ℝ := ‖T.symm.toContinuousLinearMap‖
  set u₁ := T ⟨1, 0⟩
  set u₂ := T ⟨0, 1⟩
  have hT_expand : ∀ z : PolygonPlane k,
      ‖T z‖ ^ 2 = ‖u₁‖ ^ 2 * z.fst ^ 2 + 2 * ⟪u₁, u₂⟫_ℝ * z.fst * z.snd + ‖u₂‖ ^ 2 * z.snd ^ 2 := by
    intro z
    have hz : z = z.fst • (⟨1, 0⟩ : PolygonPlane k) + z.snd • (⟨0, 1⟩ : PolygonPlane k) := by
      cases z
      change PolygonPlane.mk _ _ = PolygonPlane.mk (_ * 1 + _ * 0) (_ * 0 + _ * 1)
      congr 1 <;> ring
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, conj_trivial]
    dsimp only [u₁, u₂]
    ring
  obtain ⟨hcos_sum, hsin_sum⟩ := sum_cos_sin_double_polyAngle k
  change ∑ r : Fin N, Real.cos (2 * (2 * (r.1 : ℝ) * a)) = 0 at hcos_sum
  change ∑ r : Fin N, Real.sin (2 * (2 * (r.1 : ℝ) * a)) = 0 at hsin_sum
  have hcos_sq : ∑ r : Fin N, Real.cos (2 * (r.1 : ℝ) * a) ^ 2 = (N : ℝ) / 2 := by
    have h : ∀ r : Fin N,
        Real.cos (2 * (r.1 : ℝ) * a) ^ 2 =
          (1 + Real.cos (2 * (2 * (r.1 : ℝ) * a))) / 2 := fun r => by
      rw [Real.cos_two_mul]; ring
    simp_rw [h, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hcos_sum, add_zero]
  have hsin_sq : ∑ r : Fin N, Real.sin (2 * (r.1 : ℝ) * a) ^ 2 = (N : ℝ) / 2 := by
    have h : ∀ r : Fin N,
        Real.sin (2 * (r.1 : ℝ) * a) ^ 2 =
          (1 - Real.cos (2 * (2 * (r.1 : ℝ) * a))) / 2 := fun r => by
      have hsc := Real.sin_sq_add_cos_sq (2 * (r.1 : ℝ) * a)
      rw [Real.cos_two_mul]; linarith
    simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hcos_sum, sub_zero]
  have hsc_sum : ∑ r : Fin N, Real.cos (2 * (r.1 : ℝ) * a) * Real.sin (2 * (r.1 : ℝ) * a) = 0 := by
    have h : ∀ r : Fin N,
        Real.cos (2 * (r.1 : ℝ) * a) * Real.sin (2 * (r.1 : ℝ) * a) =
          Real.sin (2 * (2 * (r.1 : ℝ) * a)) / 2 := fun r => by
      rw [Real.sin_two_mul]; ring
    simp_rw [h, ← Finset.sum_div, hsin_sum, zero_div]
  set c : ℝ := (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) / 2
  have havg : ∀ z : PolygonPlane k,
      ∑ r : Fin N, ‖T (polyRot k r.1 z)‖ ^ 2 = (N : ℝ) * c * (z.fst ^ 2 + z.snd ^ 2) := by
    intro z
    have hterm : ∀ r : Fin N,
        ‖T (polyRot k r.1 z)‖ ^ 2 =
          (‖u₁‖ ^ 2 * z.fst ^ 2 + 2 * ⟪u₁, u₂⟫_ℝ * z.fst * z.snd + ‖u₂‖ ^ 2 * z.snd ^ 2) *
            Real.cos (2 * (r.1 : ℝ) * a) ^ 2 +
          (‖u₁‖ ^ 2 * z.snd ^ 2 - 2 * ⟪u₁, u₂⟫_ℝ * z.fst * z.snd + ‖u₂‖ ^ 2 * z.fst ^ 2) *
            Real.sin (2 * (r.1 : ℝ) * a) ^ 2 +
          (2 * ⟪u₁, u₂⟫_ℝ * (z.fst ^ 2 - z.snd ^ 2) + 2 * (‖u₂‖ ^ 2 - ‖u₁‖ ^ 2) * z.fst * z.snd) *
            (Real.cos (2 * (r.1 : ℝ) * a) * Real.sin (2 * (r.1 : ℝ) * a)) := by
      intro r
      rw [hT_expand]
      have hfst : (polyRot k r.1 z).fst =
          z.fst * Real.cos (2 * (r.1 : ℝ) * a) - z.snd * Real.sin (2 * (r.1 : ℝ) * a) := by
        dsimp only [polyRot, a]; simp
      have hsnd : (polyRot k r.1 z).snd =
          z.fst * Real.sin (2 * (r.1 : ℝ) * a) + z.snd * Real.cos (2 * (r.1 : ℝ) * a) := by
        dsimp only [polyRot, a]; simp
      rw [hfst, hsnd]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcos_sq, hsin_sq, hsc_sum]
    dsimp only [c]
    ring
  have hlow : ∀ z : PolygonPlane k,
      (N : ℝ) * ‖z‖ ^ 2 ≤ B ^ 2 * ((N : ℝ) * c * (z.fst ^ 2 + z.snd ^ 2)) := by
    intro z
    rw [← havg z, Finset.mul_sum]
    have hcard : (N : ℝ) * ‖z‖ ^ 2 = ∑ _r : Fin N, ‖z‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 : ‖z‖ ≤ B * ‖T (polyRot k r.1 z)‖ := by
      calc ‖z‖ = ‖polyRot k r.1 z‖ := ((polyRot k r.1).norm_map z).symm
        _ = ‖T.symm (T (polyRot k r.1 z))‖ := by simp
        _ ≤ B * ‖T (polyRot k r.1 z)‖ := T.symm.toContinuousLinearMap.le_opNorm _
    have h2 := pow_le_pow_left₀ (norm_nonneg z) h1 2
    linarith [show (B * ‖T (polyRot k r.1 z)‖) ^ 2 = B ^ 2 * ‖T (polyRot k r.1 z)‖ ^ 2 by ring]
  have hhigh : ∀ z : PolygonPlane k,
      (N : ℝ) * c * (z.fst ^ 2 + z.snd ^ 2) ≤ A ^ 2 * ((N : ℝ) * ‖z‖ ^ 2) := by
    intro z
    rw [← havg z]
    have hcard : A ^ 2 * ((N : ℝ) * ‖z‖ ^ 2) = ∑ _r : Fin N, A ^ 2 * ‖z‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hcard]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 : ‖T (polyRot k r.1 z)‖ ≤ A * ‖z‖ := by
      calc ‖T (polyRot k r.1 z)‖ ≤ A * ‖polyRot k r.1 z‖ := T.toContinuousLinearMap.le_opNorm _
        _ = A * ‖z‖ := by rw [(polyRot k r.1).norm_map]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (A * ‖z‖) ^ 2 = A ^ 2 * ‖z‖ ^ 2 by ring]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hc_le : c ≤ A ^ 2 := by
    have h := hhigh ⟨1, 0⟩
    rw [polyNorm_vertex] at h
    have h1 : (N : ℝ) * c ≤ (N : ℝ) * A ^ 2 := by linarith
    exact le_of_mul_le_mul_left h1 hN_pos
  have hmid : 1 ≤ B ^ 2 * c * Real.cos a ^ 2 := by
    have h := hlow ⟨Real.cos a * Real.cos a, Real.cos a * Real.sin a⟩
    rw [polyNorm_midpoint] at h
    have hsc := Real.sin_sq_add_cos_sq a
    have hsq : (Real.cos a * Real.cos a) ^ 2 + (Real.cos a * Real.sin a) ^ 2 = Real.cos a ^ 2 := by
      nlinarith
    rw [hsq] at h
    have h1 : (N : ℝ) * 1 ≤ (N : ℝ) * (B ^ 2 * c * Real.cos a ^ 2) := by linarith
    exact le_of_mul_le_mul_left h1 hN_pos
  have hprod_sq : 1 ≤ (A * B) ^ 2 * Real.cos a ^ 2 := by
    have h1 : B ^ 2 * c * Real.cos a ^ 2 ≤ B ^ 2 * A ^ 2 * Real.cos a ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (sq_nonneg B)) (sq_nonneg _)
    nlinarith
  have hcos_pos : 0 < Real.cos a := cos_polyAngle_pos k
  have hAB_nn : 0 ≤ A * B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq_ab : 1 ≤ (A * B * Real.cos a) ^ 2 := by linarith [show (A * B * Real.cos a) ^ 2 = (A * B) ^ 2 * Real.cos a ^ 2 by ring]
  have h1 : 1 ≤ (A * B) * Real.cos a := by nlinarith [mul_nonneg hAB_nn hcos_pos.le]
  exact (inv_le_iff_one_le_mul₀ hcos_pos).mpr (by linarith)

/-- Real `ℓ_∞^n` has orbit defect at most `1`. -/
private lemma orbitDefect_real_linf_le_one (n : ℕ) :
    orbitDefect ℝ (LpSpace ℝ ∞ n) ≤ 1 := by
  refine orbitDefect_le zero_le_one fun x hx y hy => ?_
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  classical
  let sgn : Fin n → ℝ := fun i => if 0 ≤ x i * y i then 1 else -1
  let U : LpSpace ℝ ∞ n ≃ₗᵢ[ℝ] LpSpace ℝ ∞ n :=
    { toFun := fun z => WithLp.toLp ∞ (fun i => sgn i * z i)
      invFun := fun z => WithLp.toLp ∞ (fun i => sgn i * z i)
      left_inv := fun z => by
        ext i
        simp only [sgn]
        split_ifs <;> ring
      right_inv := fun z => by
        ext i
        simp only [sgn]
        split_ifs <;> ring
      map_add' := fun a b => by ext i; simp [mul_add]
      map_smul' := fun c a => by ext i; simp [mul_left_comm]
      norm_map' := fun z => by
        simp only [PiLp.norm_eq_ciSup]
        congr 1; ext i
        change |sgn i * z i| = |z i|
        dsimp only [sgn]
        split_ifs <;> simp }
  have hne_fin : Nonempty (Fin n) := by
    by_contra h0
    have hn0 : n = 0 := by
      by_contra hne; exact h0 ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
    subst hn0
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, norm_zero] at hx1; norm_num at hx1
  calc orbitGap ℝ x y ≤ ‖U x - y‖ := orbitGap_le U
    _ ≤ 1 := by
        rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun i => ?_
        have hxi : |x i| ≤ 1 := by
          have := PiLp.norm_apply_le x i; rw [hx1, Real.norm_eq_abs] at this; exact this
        have hyi : |y i| ≤ 1 := by
          have := PiLp.norm_apply_le y i; rw [hy1, Real.norm_eq_abs] at this; exact this
        change |sgn i * x i - y i| ≤ 1
        dsimp only [sgn]
        have hx_b := abs_le.mp hxi
        have hy_b := abs_le.mp hyi
        split_ifs with hxy
        · rw [one_mul, abs_le]
          rcases le_total 0 (y i) with hy0 | hy0
          · rcases lt_or_ge (x i) 0 with hx0 | hx0
            · have : x i * y i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0.le hy0
              have : y i = 0 := by nlinarith
              rw [this]; constructor <;> linarith
            · constructor <;> linarith
          · rcases le_or_gt (x i) 0 with hx0 | hx0
            · constructor <;> linarith
            · have : x i * y i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0.le hy0
              have : y i = 0 := by nlinarith
              rw [this]; constructor <;> linarith
        · push Not at hxy
          rw [neg_one_mul, abs_le]
          rcases le_total 0 (y i) with hy0 | hy0
          · have hx0 : x i < 0 := by nlinarith
            constructor <;> linarith
          · have hx0 : 0 < x i := by nlinarith
            constructor <;> linarith

private lemma banachMazurDist_congr_fin {𝕂 : Type*} [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] {n m : ℕ} (h : n = m) :
    banachMazurDist 𝕂 X (EuclideanSpace 𝕂 (Fin n)) =
      banachMazurDist 𝕂 X (EuclideanSpace 𝕂 (Fin m)) := by
  subst h; rfl

/-- **Theorem 1 (sharpness and cutoff `δ < 1`)**. -/
theorem orbitDefect_banachMazur_sharp_proof :
    Claim.orbitDefect_banachMazur_sharp := by
  constructor
  · intro j hj
    set k : ℕ := j - 1
    have hj_eq : k + 1 = j := by omega
    refine ⟨PolygonPlane k, inferInstance, inferInstance, inferInstance, inferInstance,
      polygonPlane_finrank k, ?_, ?_, ?_, ?_⟩
    · have ha_eq : polyAngle k = Real.pi / (4 * (j : ℝ) + 2) := by
        unfold polyAngle; rw [hj_eq]
      set a := polyAngle k
      set δ := orbitDefect ℝ (PolygonPlane k)
      have hδ_le : δ ≤ Real.sin a := polygonPlane_orbitDefect_le k
      have hδ_nn : 0 ≤ δ := orbitDefect_nonneg _
      have hδ_lt1 : δ < 1 := lt_of_le_of_lt hδ_le (sin_polyAngle_lt_one k)
      have hbm_up : banachMazurDist ℝ (PolygonPlane k) (EuclideanSpace ℝ (Fin 2)) ≤
          (1 - δ ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [← banachMazurDist_congr_fin (𝕂 := ℝ) (polygonPlane_finrank k)]
        exact orbitDefect_banachMazur_bound_proof ℝ (PolygonPlane k) hδ_lt1
      have hbm_lo : (Real.cos a)⁻¹ ≤
          banachMazurDist ℝ (PolygonPlane k) (EuclideanSpace ℝ (Fin 2)) :=
        polygonPlane_banachMazur_ge k
      have hcos_eq : (Real.cos a)⁻¹ = (1 - Real.sin a ^ 2) ^ (-(1 / 2 : ℝ)) := by
        have hcos_pos : 0 < Real.cos a := cos_polyAngle_pos k
        have h1s : 1 - Real.sin a ^ 2 = Real.cos a ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq a]
        rw [h1s, ← Real.rpow_natCast, ← Real.rpow_mul hcos_pos.le]
        norm_num
        exact (Real.rpow_neg_one (Real.cos a)).symm
      have h1_sub_δ_pos : 0 < 1 - δ ^ 2 := by nlinarith
      have h1_sub_s_pos : 0 < 1 - Real.sin a ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq a
        have hc := cos_polyAngle_pos k
        nlinarith
      have hineq : (1 - Real.sin a ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - δ ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [← hcos_eq]; exact hbm_lo.trans hbm_up
      have hsq_le : 1 - δ ^ 2 ≤ 1 - Real.sin a ^ 2 := by
        have hpow := Real.rpow_le_rpow_of_nonpos h1_sub_s_pos
          (by nlinarith [hδ_le, hδ_nn] : 1 - Real.sin a ^ 2 ≤ 1 - δ ^ 2) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        -- Both directions give equality
        have hinv1 : ((1 - Real.sin a ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - Real.sin a ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1_sub_s_pos.le]; norm_num
          exact Real.rpow_neg_one _
        have hinv2 : ((1 - δ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - δ ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1_sub_δ_pos.le]; norm_num
          exact Real.rpow_neg_one _
        have hsq : (1 - Real.sin a ^ 2)⁻¹ ≤ (1 - δ ^ 2)⁻¹ := by
          rw [← hinv1, ← hinv2]
          exact pow_le_pow_left₀ (Real.rpow_pos_of_pos h1_sub_s_pos _).le hineq 2
        exact (inv_le_inv₀ h1_sub_s_pos h1_sub_δ_pos).mp hsq
      have hδ_ge : Real.sin a ≤ δ := by nlinarith [sin_polyAngle_pos k]
      rw [← ha_eq]
      exact le_antisymm hδ_le hδ_ge
    · have hδ_eq : orbitDefect ℝ (PolygonPlane k) = Real.sin (polyAngle k) := by
        have hδ_le := polygonPlane_orbitDefect_le k
        have hδ_nn := orbitDefect_nonneg (𝕂 := ℝ) (PolygonPlane k)
        have hδ_lt1 : orbitDefect ℝ (PolygonPlane k) < 1 :=
          lt_of_le_of_lt hδ_le (sin_polyAngle_lt_one k)
        have hbm_up : banachMazurDist ℝ (PolygonPlane k) (EuclideanSpace ℝ (Fin 2)) ≤
            (1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2) ^ (-(1 / 2 : ℝ)) := by
          rw [← banachMazurDist_congr_fin (𝕂 := ℝ) (polygonPlane_finrank k)]
          exact orbitDefect_banachMazur_bound_proof ℝ (PolygonPlane k) hδ_lt1
        have hbm_lo := polygonPlane_banachMazur_ge k
        have h1_sub_δ_pos : 0 < 1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2 := by nlinarith
        have hcos_pos := cos_polyAngle_pos k
        have hinv2 : ((1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 =
            (1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1_sub_δ_pos.le]; norm_num
          exact Real.rpow_neg_one _
        have hsq : (Real.cos (polyAngle k) ^ 2)⁻¹ ≤
            (1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2)⁻¹ := by
          rw [← inv_pow, ← hinv2]
          exact pow_le_pow_left₀ (inv_pos.mpr hcos_pos).le (hbm_lo.trans hbm_up) 2
        have h1 := (inv_le_inv₀ (sq_pos_of_pos hcos_pos) h1_sub_δ_pos).mp hsq
        have hsc := Real.sin_sq_add_cos_sq (polyAngle k)
        nlinarith [sin_polyAngle_pos k]
      rw [hδ_eq]
      exact sin_polyAngle_pos k
    · exact lt_of_le_of_lt (polygonPlane_orbitDefect_le k) (sin_polyAngle_lt_one k)
    · have hδ_le := polygonPlane_orbitDefect_le k
      have hδ_lt1 : orbitDefect ℝ (PolygonPlane k) < 1 :=
        lt_of_le_of_lt hδ_le (sin_polyAngle_lt_one k)
      have hbm_up : banachMazurDist ℝ (PolygonPlane k) (EuclideanSpace ℝ (Fin 2)) ≤
          (1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [← banachMazurDist_congr_fin (𝕂 := ℝ) (polygonPlane_finrank k)]
        exact orbitDefect_banachMazur_bound_proof ℝ (PolygonPlane k) hδ_lt1
      have hbm_lo := polygonPlane_banachMazur_ge k
      have hcos_pos := cos_polyAngle_pos k
      have h1_sub_δ_pos : 0 < 1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2 := by
        nlinarith [orbitDefect_nonneg (𝕂 := ℝ) (PolygonPlane k)]
      have hcos_le : (1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
          (Real.cos (polyAngle k))⁻¹ := by
        have h1 : Real.cos (polyAngle k) ^ 2 ≤ 1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2 := by
          have hsc := Real.sin_sq_add_cos_sq (polyAngle k)
          nlinarith [orbitDefect_nonneg (𝕂 := ℝ) (PolygonPlane k), sin_polyAngle_pos k]
        have hinv : (1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2)⁻¹ ≤
            (Real.cos (polyAngle k) ^ 2)⁻¹ :=
          (inv_le_inv₀ h1_sub_δ_pos (sq_pos_of_pos hcos_pos)).mpr h1
        have hinv2 : ((1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 =
            (1 - (orbitDefect ℝ (PolygonPlane k)) ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1_sub_δ_pos.le]; norm_num
          exact Real.rpow_neg_one _
        rw [← inv_pow] at hinv
        nlinarith [Real.rpow_pos_of_pos h1_sub_δ_pos (-(1 / 2 : ℝ)), inv_pos.mpr hcos_pos]
      exact le_antisymm hbm_up (hcos_le.trans hbm_lo)
  · intro n hn
    refine ⟨orbitDefect_real_linf_le_one n, ?_⟩
    have h := banachMazurDist_lpSpace_eq (𝕂 := ℝ) (p := ∞) hn
    simp only [lpExponentGap, ↓reduceIte] at h
    rw [h, Real.sqrt_eq_rpow]

end Theorem1Sharp

end TruthMines.Results.FiniteDimensionalRotationStability
