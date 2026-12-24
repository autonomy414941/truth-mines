module

public import TruthMines.Results.MorreySymmetricStrainQuartic.HeatFlow
public import TruthMines.Results.MorreyAnisotropicDM.AlgebraicFoundations
public import TruthMines.Results.MorreyAnisotropicDM.QCImpRC

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Algebraic Cone Decomposition, Sharp `SRC` Necessity, and `SPC` / `PCS` Classification

This module completes the bidirectional semi-algebraic classifications for
`symStrainQuartic a b c` across all `a, b, c ∈ ℝ`:

1. **Convex sub-cone (`b + 2 c ≤ 0` inside `SymStrainSRCRegion`)**:
   In `(A, B, C) = (16 a + 4 b + c, -4 b - 2 c, c)` coordinates where
   `16 (W_{a, b, c} ∘ symPart)(X) = A (Tr X)⁴ + B (Tr X)² |ζ(X)|² + C |ζ(X)|⁴`, we have
   `A, B, C ≥ 0` and `B² ≤ 36 A C`, yielding `ConvexOn ℝ Set.univ`, `Polyconvex`, and `Quasiconvex`
   for `symStrainQuarticLift a b c`.
2. **Sufficiency (`SymStrainSRCRegion → Quasiconvex ∘ symPart`)**:
   Every `(a, b, c)` in `SymStrainSRCRegion` either lies in the convex sub-cone `b + 2 c ≤ 0` or
   decomposes on `-b / 2 < c ≤ -2 b` as a nonnegative combination of `(Tr X)⁴` and
   `extremeSymStrainQuarticLift t` with `t = -b / (c - b) ∈ [1 / 3, 2 / 3]`.
3. **Necessity (`SymmetricRankOneConvex → SymStrainSRCRegion`)**:
   Explicit symmetrized rank-one line tests via `quartic_convexOn_univ_iff`.
4. **Sharp `SPC` and `PCS` classification (`0 ≤ 16 a + 4 b + c`)**:
   - Necessity of `0 ≤ 16 a + 4 b + c` for `PolyconvexAtSym (symStrainQuartic a b c)` (`0 ≤ a`) via
     a two-step symmetric `(S, det S)`-Jensen witness around `(I₂, 1)`;
   - Sufficiency of `SymStrainSRCRegion a b c ∧ 0 ≤ 16 a + 4 b + c` for
     `SymmetricPolyconvex (symStrainQuartic a b c)` via `sSup` of the affine subgradients certified
     in `polyconvex_extremeLift_subgradient_nonneg` for `t ∈ [1 / 2, 2 / 3]`, combined with convex
     decomposition for `-b < c ≤ -2 b`.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory Set
open TruthMines.Results.MorreyAnisotropicDM

namespace TruthMines.Results.MorreySymmetricStrainQuartic

/-! ### 1. Closure of `Quasiconvex` and `Polyconvex` under nonnegative combinations -/

lemma symStrainQuarticLift_eq_coords (a b c : ℝ) (X : Mat2) :
    symStrainQuarticLift a b c X =
      ((16 * a + 4 * b + c) * divTrace X ^ 4 +
        (-4 * b - 2 * c) * divTrace X ^ 2 * shearSq X +
        c * shearSq X ^ 2) / 16 := by
  simp only [symStrainQuarticLift, symStrainQuartic, symPart, divTrace, shearSq, shearDiag,
    shearOff, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

lemma quasiconvex_nonneg_comb {f₁ f₂ : Mat2 → ℝ} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (hq₁ : Quasiconvex f₁) (hq₂ : Quasiconvex f₂) :
    Quasiconvex (fun X => w₁ * f₁ X + w₂ * f₂ X) := by
  intro A φ hφ hsupp
  have hJ_cont : Continuous (fun x => A + jac φ x) := by
    refine continuous_const.add (continuous_pi fun i => continuous_pi fun j => ?_)
    dsimp [jac]
    have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    have hev : Continuous (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L (Pi.single j 1)) :=
      ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1) |>.continuous
    exact (continuous_apply i).comp (hev.comp hfd)
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : unitSquare ⊆ Set.pi Set.univ fun _ : Fin 2 => Set.Icc (0 : ℝ) 1 :=
    fun x hx i hi => Set.Ioo_subset_Icc_self (hx i hi)
  have hi₁ : IntegrableOn (fun x => w₁ * f₁ (A + jac φ x)) unitSquare volume :=
    (((continuous_const.mul (hc₁.comp hJ_cont)).continuousOn.integrableOn_compact hK).mono_set hsub)
  have hi₂ : IntegrableOn (fun x => w₂ * f₂ (A + jac φ x)) unitSquare volume :=
    (((continuous_const.mul (hc₂.comp hJ_cont)).continuousOn.integrableOn_compact hK).mono_set hsub)
  rw [MeasureTheory.integral_add hi₁ hi₂,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hq₁ A φ hφ hsupp) hw₁)
    (mul_le_mul_of_nonneg_left (hq₂ A φ hφ hsupp) hw₂)

lemma polyconvex_nonneg_comb {f₁ f₂ : Mat2 → ℝ} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hp₁ : Polyconvex f₁) (hp₂ : Polyconvex f₂) :
    Polyconvex (fun X => w₁ * f₁ X + w₂ * f₂ X) := by
  rcases hp₁ with ⟨g₁, hg₁, hf₁⟩
  rcases hp₂ with ⟨g₂, hg₂, hf₂⟩
  refine ⟨fun p => w₁ * g₁ p + w₂ * g₂ p, ?_, fun X => by dsimp only; rw [hf₁ X, hf₂ X]⟩
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ α β hα hβ hαβ
  have h1 := hg₁.2 (Set.mem_univ x) (Set.mem_univ y) hα hβ hαβ
  have h2 := hg₂.2 (Set.mem_univ x) (Set.mem_univ y) hα hβ hαβ
  simp only [smul_eq_mul] at h1 h2 ⊢
  nlinarith

lemma polyconvex_of_convexOn {f : Mat2 → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Polyconvex f := by
  refine ⟨fun p => f p.1, ⟨convex_univ, ?_⟩, fun _ => rfl⟩
  intro x _ y _ α β hα hβ hαβ
  exact hf.2 (Set.mem_univ x.1) (Set.mem_univ y.1) hα hβ hαβ

/-! ### 2. Convex sub-cone (`A, B, C ≥ 0`, `B² ≤ 36 A C`) -/

private lemma hasDerivAt_congr_abc {f g : ℝ → ℝ} {f' g' s₀ : ℝ}
    (hg : HasDerivAt g g' s₀) (hf : ∀ s, f s = g s) (hf' : f' = g') :
    HasDerivAt f f' s₀ := by
  have hfg : f = g := funext hf
  subst hfg hf'
  exact hg

private lemma hasDerivAt_coords_abc {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => divTrace (Y s)) (divTrace V) s₀ ∧
    HasDerivAt (fun s => shearDiag (Y s)) (shearDiag V) s₀ ∧
    HasDerivAt (fun s => shearOff (Y s)) (shearOff V) s₀ ∧
    HasDerivAt (fun s => shearSq (Y s)) (2 * shearDot (Y s₀) V) s₀ := by
  have hd : HasDerivAt (fun s => divTrace (Y s)) (divTrace V) s₀ :=
    hasDerivAt_congr_abc (HasDerivAt.add (hY 0 0) (hY 1 1)) (fun s => by simp [divTrace]) rfl
  have hzr : HasDerivAt (fun s => shearDiag (Y s)) (shearDiag V) s₀ :=
    hasDerivAt_congr_abc (HasDerivAt.sub (hY 0 0) (hY 1 1)) (fun s => by simp [shearDiag]) rfl
  have hzi : HasDerivAt (fun s => shearOff (Y s)) (shearOff V) s₀ :=
    hasDerivAt_congr_abc (HasDerivAt.add (hY 0 1) (hY 1 0)) (fun s => by simp [shearOff]) rfl
  have hsq : HasDerivAt (fun s => shearSq (Y s)) (2 * shearDot (Y s₀) V) s₀ :=
    hasDerivAt_congr_abc (HasDerivAt.add (hzr.pow 2) (hzi.pow 2)) (fun s => by simp [shearSq])
      (by simp [shearDot]; ring)
  exact ⟨hd, hzr, hzi, hsq⟩

private def liftDerivABC (A B C : ℝ) (X V : Mat2) : ℝ :=
  (4 * A * divTrace X ^ 3 * divTrace V +
    2 * B * (divTrace X * divTrace V * shearSq X + divTrace X ^ 2 * shearDot X V) +
    4 * C * shearSq X * shearDot X V) / 16

private def liftHessABC (A B C : ℝ) (X V : Mat2) : ℝ :=
  (12 * A * divTrace X ^ 2 * divTrace V ^ 2 +
    2 * B * (divTrace V ^ 2 * shearSq X + 4 * divTrace X * divTrace V * shearDot X V +
      divTrace X ^ 2 * shearSq V) +
    4 * C * (shearSq X * shearSq V + 2 * shearDot X V ^ 2)) / 16

private lemma liftHessABC_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hdisc : B ^ 2 ≤ 36 * A * C) (X V : Mat2) :
    0 ≤ liftHessABC A B C X V := by
  have hid : 16 * liftHessABC A B C X V =
      2 * B * ((divTrace V * shearDiag X + divTrace X * shearDiag V) ^ 2 +
        (divTrace V * shearOff X + divTrace X * shearOff V) ^ 2) +
      4 * C * (shearDiag X * shearOff V - shearOff X * shearDiag V) ^ 2 +
      (12 * A * (divTrace X * divTrace V) ^ 2 +
        4 * B * (divTrace X * divTrace V) * shearDot X V +
        12 * C * shearDot X V ^ 2) := by
    unfold liftHessABC shearSq shearDot
    ring
  have hq : 0 ≤ 12 * A * (divTrace X * divTrace V) ^ 2 +
      4 * B * (divTrace X * divTrace V) * shearDot X V +
      12 * C * shearDot X V ^ 2 := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by subst hA0; nlinarith [sq_nonneg B]
      subst hA0; subst hB0
      have : 0 ≤ 12 * C * shearDot X V ^ 2 := by positivity
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hidq : 3 * A * (12 * A * (divTrace X * divTrace V) ^ 2 +
          4 * B * (divTrace X * divTrace V) * shearDot X V + 12 * C * shearDot X V ^ 2) =
          (6 * A * (divTrace X * divTrace V) + B * shearDot X V) ^ 2 +
          (36 * A * C - B ^ 2) * shearDot X V ^ 2 := by ring
      have hrhs : 0 ≤ (6 * A * (divTrace X * divTrace V) + B * shearDot X V) ^ 2 +
          (36 * A * C - B ^ 2) * shearDot X V ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      nlinarith
  have htot : 0 ≤ 16 * liftHessABC A B C X V := by
    rw [hid]
    have t1 : 0 ≤ 2 * B * ((divTrace V * shearDiag X + divTrace X * shearDiag V) ^ 2 +
        (divTrace V * shearOff X + divTrace X * shearOff V) ^ 2) := by positivity
    have t3 : 0 ≤ 4 * C * (shearDiag X * shearOff V - shearOff X * shearDiag V) ^ 2 := by positivity
    linarith
  linarith

lemma convexOn_and_quasiconvex_of_ABC {a b c : ℝ}
    (hA : 0 ≤ 16 * a + 4 * b + c) (hB : 0 ≤ -4 * b - 2 * c) (hC : 0 ≤ c)
    (hdisc : (-4 * b - 2 * c) ^ 2 ≤ 36 * (16 * a + 4 * b + c) * c) :
    ConvexOn ℝ Set.univ (symStrainQuarticLift a b c) ∧
    Polyconvex (symStrainQuarticLift a b c) ∧
    Quasiconvex (symStrainQuarticLift a b c) := by
  set A := 16 * a + 4 * b + c
  set B := -4 * b - 2 * c
  set C := c
  have hcvx : ConvexOn ℝ Set.univ (symStrainQuarticLift a b c) := by
    -- Reduce general convex combinations on `Mat2` to 1D lines via `quartic_convexOn_univ_iff`.
    refine ⟨convex_univ, ?_⟩
    intro X _ Y _ w₁ w₂ hw₁ hw₂ hw
    let V := Y - X
    set c₄ : ℝ := symStrainQuarticLift a b c V
    set c₃ : ℝ := liftDerivABC A B C V X
    set c₂ : ℝ := liftHessABC A B C X V / 2
    set c₁ : ℝ := liftDerivABC A B C X V
    set c₀ : ℝ := symStrainQuarticLift a b c X
    have hline : ∀ s : ℝ, symStrainQuarticLift a b c (X + s • V) =
        c₄ * s ^ 4 + c₃ * s ^ 3 + c₂ * s ^ 2 + c₁ * s + c₀ := by
      intro s
      simp only [c₄, c₃, c₂, c₁, c₀, symStrainQuarticLift_eq_coords, A, B, C,
        liftDerivABC, liftHessABC, divTrace, shearSq, shearDot, shearDiag, shearOff,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h1d : ConvexOn ℝ Set.univ (fun s : ℝ => symStrainQuarticLift a b c (X + s • V)) := by
      have hrw : (fun s : ℝ => symStrainQuarticLift a b c (X + s • V)) =
          fun s : ℝ => c₄ * s ^ 4 + c₃ * s ^ 3 + c₂ * s ^ 2 + c₁ * s + c₀ := funext hline
      rw [hrw, quartic_convexOn_univ_iff]
      intro s
      have hshift : 6 * c₄ * s ^ 2 + 3 * c₃ * s + c₂ = liftHessABC A B C (X + s • V) V / 2 := by
        simp only [c₄, c₃, c₂, symStrainQuarticLift_eq_coords, A, B, C, liftDerivABC, liftHessABC,
          divTrace, shearSq, shearDot, shearDiag, shearOff, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      rw [hshift]
      exact div_nonneg (liftHessABC_nonneg hA hB hC hdisc (X + s • V) V) (by norm_num)
    have hstep := h1d.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) hw₁ hw₂ hw
    have h0 : X + (0 : ℝ) • V = X := by simp
    have h1 : X + (1 : ℝ) • V = Y := by simp [V]
    have hcomb : X + (w₁ • (0 : ℝ) + w₂ • (1 : ℝ)) • V = w₁ • X + w₂ • Y := by
      have hw1 : w₁ = 1 - w₂ := by linarith
      ext i j
      simp only [V, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hw1]; ring
    dsimp only at hstep
    rw [hcomb, h0, h1] at hstep
    exact hstep
  have hpc : Polyconvex (symStrainQuarticLift a b c) := polyconvex_of_convexOn hcvx
  have hqc : Quasiconvex (symStrainQuarticLift a b c) := by
    let cont_e : ∀ i j : Fin 2, Continuous (fun M : Mat2 => M i j) := fun i j =>
      ((continuous_apply j).comp (continuous_apply i))
    have hdf_c : Continuous (fun p : Mat2 × Mat2 => liftDerivABC A B C p.1 p.2) := by
      have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) := (cont_e 0 0).comp continuous_fst
      have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) := (cont_e 0 1).comp continuous_fst
      have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) := (cont_e 1 0).comp continuous_fst
      have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) := (cont_e 1 1).comp continuous_fst
      have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) := (cont_e 0 0).comp continuous_snd
      have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) := (cont_e 0 1).comp continuous_snd
      have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) := (cont_e 1 0).comp continuous_snd
      have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) := (cont_e 1 1).comp continuous_snd
      have dX := x00.add x11
      have dV := v00.add v11
      have z2X := ((x00.sub x11).pow 2).add ((x01.add x10).pow 2)
      have zDot := ((x00.sub x11).mul (v00.sub v11)).add ((x01.add x10).mul (v01.add v10))
      unfold liftDerivABC divTrace shearSq shearDot shearDiag shearOff
      exact ((((continuous_const.mul (dX.pow 3)).mul dV).add
        (continuous_const.mul (((dX.mul dV).mul z2X).add ((dX.pow 2).mul zDot)))).add
        ((continuous_const.mul z2X).mul zDot)).div_const 16
    have hhfq_c : Continuous (fun p : Mat2 × Mat2 => liftHessABC A B C p.1 p.2) := by
      have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) := (cont_e 0 0).comp continuous_fst
      have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) := (cont_e 0 1).comp continuous_fst
      have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) := (cont_e 1 0).comp continuous_fst
      have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) := (cont_e 1 1).comp continuous_fst
      have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) := (cont_e 0 0).comp continuous_snd
      have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) := (cont_e 0 1).comp continuous_snd
      have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) := (cont_e 1 0).comp continuous_snd
      have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) := (cont_e 1 1).comp continuous_snd
      have dX := x00.add x11
      have dV := v00.add v11
      have z2X := ((x00.sub x11).pow 2).add ((x01.add x10).pow 2)
      have z2V := ((v00.sub v11).pow 2).add ((v01.add v10).pow 2)
      have zDot := ((x00.sub x11).mul (v00.sub v11)).add ((x01.add x10).mul (v01.add v10))
      unfold liftHessABC divTrace shearSq shearDot shearDiag shearOff
      exact ((((continuous_const.mul (dX.pow 2)).mul (dV.pow 2)).add
        (continuous_const.mul ((((dV.pow 2).mul z2X).add
          (((continuous_const.mul dX).mul dV).mul zDot)).add ((dX.pow 2).mul z2V)))).add
        (continuous_const.mul ((z2X.mul z2V).add (continuous_const.mul (zDot.pow 2))))).div_const 16
    refine quasiconvex_of_anisoNullPair_heatFlow (fun _ => 0)
      (continuous_symStrainQuarticLift a b c) hdf_c
      (fun X V₁ V₂ => by
        simp only [liftDerivABC, divTrace, shearSq, shearDot, shearDiag, shearOff,
          Matrix.add_apply]
        ring)
      (fun {Y V s₀} hY => ?_)
      hhfq_c
      (fun {Y W W' s₀} hY hW => ?_)
      (fun X D₁ D₂ _ => ?_)
    · obtain ⟨hd, _, _, hsq⟩ := hasDerivAt_coords_abc hY
      have h1 := (hd.pow 4).const_mul A
      have h2 := (HasDerivAt.mul (hd.pow 2) hsq).const_mul B
      have h3 := (hsq.pow 2).const_mul C
      exact hasDerivAt_congr_abc (((HasDerivAt.add h1 h2).add h3).div_const 16)
        (fun s => by rw [symStrainQuarticLift_eq_coords a b c (Y s)]; simp [A, B, C]; ring)
        (by simp [liftDerivABC]; ring)
    · obtain ⟨hdY, hzrY, hziY, hsqY⟩ := hasDerivAt_coords_abc hY
      obtain ⟨hdW, hzrW, hziW, _⟩ := hasDerivAt_coords_abc hW
      have hdot : HasDerivAt (fun s => shearDot (Y s) (W s))
          (shearSq (W s₀) + shearDot (Y s₀) W') s₀ :=
        hasDerivAt_congr_abc (HasDerivAt.add (HasDerivAt.mul hzrY hzrW) (HasDerivAt.mul hziY hziW))
          (fun s => by simp [shearDot])
          (by simp [shearSq, shearDot]; ring)
      have hA1 := (HasDerivAt.mul (hdY.pow 3) hdW).const_mul (4 * A)
      have hB1 := (HasDerivAt.add (HasDerivAt.mul (HasDerivAt.mul hdY hdW) hsqY)
        (HasDerivAt.mul (hdY.pow 2) hdot)).const_mul (2 * B)
      have hC1 := (HasDerivAt.mul hsqY hdot).const_mul (4 * C)
      exact hasDerivAt_congr_abc (((HasDerivAt.add hA1 hB1).add hC1).div_const 16)
        (fun s => by simp [liftDerivABC]; ring)
        (by simp [liftHessABC, liftDerivABC]; ring)
    · simp only [zero_mul, Finset.sum_const_zero, add_zero]
      exact add_nonneg (liftHessABC_nonneg hA hB hC hdisc X D₁)
        (liftHessABC_nonneg hA hB hC hdisc X D₂)
  exact ⟨hcvx, hpc, hqc⟩

lemma convexSubcone_of_srcRegion_le {a b c : ℝ} (h : SymStrainSRCRegion a b c)
    (hb2c : b + 2 * c ≤ 0) :
    ConvexOn ℝ Set.univ (symStrainQuarticLift a b c) ∧
    Polyconvex (symStrainQuarticLift a b c) ∧
    Quasiconvex (symStrainQuarticLift a b c) := by
  rcases h with ⟨ha, hb, hc, h2bc, _, himp⟩
  have hcvx_ineq := himp hb2c
  have hB : 0 ≤ -4 * b - 2 * c := by linarith
  have hdisc : (-4 * b - 2 * c) ^ 2 ≤ 36 * (16 * a + 4 * b + c) * c := by
    have hid : 36 * (16 * a + 4 * b + c) * c - (-4 * b - 2 * c) ^ 2 =
        16 * (36 * a * c - (b ^ 2 - 8 * b * c - 2 * c ^ 2)) := by ring
    linarith
  have hA : 0 ≤ 16 * a + 4 * b + c := by
    by_cases hc0 : c = 0
    · subst hc0
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      subst hb0
      linarith
    · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      nlinarith [sq_nonneg (-4 * b - 2 * c)]
  exact convexOn_and_quasiconvex_of_ABC hA hB hc hdisc

/-! ### 3. Sufficiency: `SymStrainSRCRegion → Quasiconvex (symStrainQuarticLift a b c)` -/

theorem srcRegion_imp_quasiconvex_lift {a b c : ℝ} (h : SymStrainSRCRegion a b c) :
    Quasiconvex (symStrainQuarticLift a b c) := by
  by_cases hb2c : b + 2 * c ≤ 0
  · exact (convexSubcone_of_srcRegion_le h hb2c).2.2
  · push Not at hb2c
    rcases h with ⟨ha, hb, hc, h2bc, h3b2, _⟩
    have hb_neg : b < 0 := by
      by_contra hbn
      have hb0 : b = 0 := le_antisymm hb (not_lt.mp hbn)
      subst hb0
      linarith
    have hcb_pos : 0 < c - b := by linarith
    set t : ℝ := -b / (c - b)
    set δ : ℝ := a - 3 * b ^ 2 / (8 * (c - b))
    have ht₁ : 1 / 3 ≤ t := by
      dsimp [t]
      rw [le_div_iff₀ hcb_pos]
      linarith
    have ht₂ : t ≤ 2 / 3 := by
      dsimp [t]
      rw [div_le_iff₀ hcb_pos]
      linarith
    have hδ : 0 ≤ δ := by
      dsimp [δ]
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have htr_qc : Quasiconvex (symStrainQuarticLift 1 0 0) :=
      (convexOn_and_quasiconvex_of_ABC (a := 1) (b := 0) (c := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    have hcomb := quasiconvex_nonneg_comb hδ (le_of_lt hcb_pos)
      (continuous_symStrainQuarticLift 1 0 0)
      (continuous_symStrainQuarticLift (3 * t ^ 2 / 8) (-t) (1 - t))
      htr_qc (quasiconvex_extremeSymStrainQuarticLift ht₁ ht₂)
    convert hcomb using 1
    ext X
    dsimp [extremeSymStrainQuarticLift, symStrainQuarticLift, symStrainQuartic, δ, t]
    have hcb_ne : c - b ≠ 0 := ne_of_gt hcb_pos
    field_simp
    ring

/-! ### 4. Sharp necessity: `SymmetricRankOneConvex → SymStrainSRCRegion` -/

theorem symmetricRankOneConvex_imp_srcRegion {a b c : ℝ}
    (hsrc : SymmetricRankOneConvex (symStrainQuartic a b c)) :
    SymStrainSRCRegion a b c := by
  have hsym0 : IsSymMat2 (0 : Mat2) := by rw [isSymMat2_iff]; rfl
  have hsymI : IsSymMat2 !![(1 : ℝ), 0; 0, 1] := by rw [isSymMat2_iff]; rfl
  -- 1) `0 ≤ a` from `S = 0, p = ![1, 0], q = ![1, 0]`:
  have ha : 0 ≤ a := by
    have h1 := hsrc 0 hsym0 ![1, 0] ![1, 0]
    have hexp : (fun s : ℝ => symStrainQuartic a b c (0 + s • symRankOne ![1, 0] ![1, 0])) =
        fun s : ℝ => a * s ^ 4 + 0 * s ^ 3 + 0 * s ^ 2 + 0 * s + 0 := by
      ext s
      simp only [symStrainQuartic, symRankOne, symPart, rankOne, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have := h1 1
    linarith
  -- 2) `0 ≤ c` from `S = 0, p = ![1, 0], q = ![0, 2]`:
  have hc : 0 ≤ c := by
    have h1 := hsrc 0 hsym0 ![1, 0] ![0, 2]
    have hexp : (fun s : ℝ => symStrainQuartic a b c (0 + s • symRankOne ![1, 0] ![0, 2])) =
        fun s : ℝ => c * s ^ 4 + 0 * s ^ 3 + 0 * s ^ 2 + 0 * s + 0 := by
      ext s
      simp only [symStrainQuartic, symRankOne, symPart, rankOne, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have := h1 1
    linarith
  -- 3) `2 * b + c ≤ 0` (and hence `b ≤ 0`) from `S = I₂, p = ![1, 0], q = ![0, 2]`:
  have h2bc : 2 * b + c ≤ 0 := by
    have h1 := hsrc !![(1 : ℝ), 0; 0, 1] hsymI ![1, 0] ![0, 2]
    have hexp : (fun s : ℝ => symStrainQuartic a b c
        (!![(1 : ℝ), 0; 0, 1] + s • symRankOne ![1, 0] ![0, 2])) =
        fun s : ℝ => c * s ^ 4 + 0 * s ^ 3 + (-4 * b - 2 * c) * s ^ 2 + 0 * s +
          (16 * a + 4 * b + c) := by
      ext s
      simp only [symStrainQuartic, symRankOne, symPart, rankOne, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have := h1 0
    linarith
  have hb : b ≤ 0 := by linarith
  -- 4) `3 * b ^ 2 ≤ 8 * a * (c - b)` from `S = diag(x, y), p = ![1, 0], q = ![1, 0]`:
  have hdiag10 : ∀ x y : ℝ,
      0 ≤ 6 * a * x ^ 2 + (12 * a + 3 * b) * x * y + (6 * a + 2 * b + c) * y ^ 2 := by
    intro x y
    have hsymD : IsSymMat2 !![x, 0; 0, y] := by rw [isSymMat2_iff]; rfl
    have h1 := hsrc !![x, 0; 0, y] hsymD ![1, 0] ![1, 0]
    set c₃ : ℝ := 4 * a * (x + y) ^ 3 + 2 * b * (x + y) * y + b * (x + y) ^ 2 * 0 + 0
    have hexp : (fun s : ℝ => symStrainQuartic a b c
        (!![x, 0; 0, y] + s • symRankOne ![1, 0] ![1, 0])) =
        fun s : ℝ => a * s ^ 4 + (4 * a * (x + y) + b * y) * s ^ 3 +
          (6 * a * x ^ 2 + (12 * a + 3 * b) * x * y + (6 * a + 2 * b + c) * y ^ 2) * s ^ 2 +
          (4 * a * (x + y) ^ 3 + 2 * b * (x + y) * x * y + b * (x + y) ^ 2 * y +
            2 * c * x * y ^ 2) * s +
          (a * (x + y) ^ 4 + b * (x + y) ^ 2 * (x * y) + c * (x * y) ^ 2) := by
      ext s
      simp only [symStrainQuartic, symRankOne, symPart, rankOne, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have := h1 0
    linarith
  have h3b2 : 3 * b ^ 2 ≤ 8 * a * (c - b) := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_contra hbn
        have hlt : b < 0 := lt_of_le_of_ne hb hbn
        have htest := hdiag10 ((2 * b + c - 1) / (3 * b)) 1
        have hmul : 3 * b * ((2 * b + c - 1) / (3 * b)) = 2 * b + c - 1 := by
          have hb3 : 3 * b ≠ 0 := by linarith
          field_simp
        nlinarith
      subst hb0
      norm_num
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have htest := hdiag10 (-(12 * a + 3 * b)) (12 * a)
      have hid : 6 * a * (-(12 * a + 3 * b)) ^ 2 +
          (12 * a + 3 * b) * (-(12 * a + 3 * b)) * (12 * a) +
          (6 * a + 2 * b + c) * (12 * a) ^ 2 =
          18 * a * (8 * a * (c - b) - 3 * b ^ 2) := by ring
      rw [hid] at htest
      nlinarith
  -- 5) When `b + 2 * c ≤ 0`, test general diagonal rank-one `symRankOne ![√u, √v] ![√u, -√v]`:
  refine ⟨ha, hb, hc, h2bc, h3b2, fun hb2c => ?_⟩
  have hTq_test : ∀ (T q hT : ℝ), |hT| ≤ 1 →
      0 ≤ ((6 * (16 * a + 4 * b + c) * hT ^ 2 + (-4 * b - 2 * c)) * T ^ 2 +
        4 * (-4 * b - 2 * c) * hT * T * q +
        ((-4 * b - 2 * c) * hT ^ 2 + 6 * c) * q ^ 2) := by
    intro T q hT hhT
    have hbd := abs_le.mp hhT
    set u : ℝ := (1 + hT) / 2
    set v : ℝ := (1 - hT) / 2
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    let p_v : Fin 2 → ℝ := ![Real.sqrt u, Real.sqrt v]
    let q_v : Fin 2 → ℝ := ![Real.sqrt u, -Real.sqrt v]
    let S₀ : Mat2 := !![(T + q) / 2, 0; 0, (T - q) / 2]
    have hS₀ : IsSymMat2 S₀ := by rw [isSymMat2_iff]; rfl
    have h1 := hsrc S₀ hS₀ p_v q_v
    have hru : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu
    have hrv : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv
    have hB_eq : symRankOne p_v q_v = !![u, 0; 0, -v] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, symRankOne, symPart, rankOne, p_v, q_v,
          Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      · linarith [hru]
      · ring
      · ring
      · linarith [hrv]
    rw [hB_eq] at h1
    set A := 16 * a + 4 * b + c
    set B := -4 * b - 2 * c
    set C := c
    set r₄ : ℝ := (A * hT ^ 4 + B * hT ^ 2 + C) / 16
    set r₃ : ℝ := (4 * A * T * hT ^ 3 + 2 * B * (T * hT + hT ^ 2 * q) + 4 * C * q) / 16
    set r₂ : ℝ := ((6 * A * hT ^ 2 + B) * T ^ 2 + 4 * B * hT * T * q +
      (B * hT ^ 2 + 6 * C) * q ^ 2) / 16
    set r₁ : ℝ := (4 * A * T ^ 3 * hT + 2 * B * (T * hT * q ^ 2 + T ^ 2 * q) + 4 * C * q ^ 3) / 16
    set r₀ : ℝ := (A * T ^ 4 + B * T ^ 2 * q ^ 2 + C * q ^ 4) / 16
    have hexp : (fun s : ℝ => symStrainQuartic a b c (S₀ + s • !![u, 0; 0, -v])) =
        fun s : ℝ => r₄ * s ^ 4 + r₃ * s ^ 3 + r₂ * s ^ 2 + r₁ * s + r₀ := by
      ext s
      simp only [symStrainQuartic, S₀, u, v, r₄, r₃, r₂, r₁, r₀, A, B, C,
        Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have h0 := h1 0
    dsimp [r₂, A, B, C] at h0
    linarith
  by_cases hc0 : c = 0
  · subst hc0
    by_cases hb0 : b = 0
    · subst hb0; norm_num
    · exfalso
      have hb_lt : b < 0 := lt_of_le_of_ne hb hb0
      set A := 16 * a + 4 * b
      set B := -4 * b
      have hBp : 0 < B := by dsimp [B]; linarith
      set hT : ℝ := min (1 / 2) (Real.sqrt (B / (4 * (|A| + 1))))
      have hhT_pos : 0 < hT := lt_min (by norm_num)
        (Real.sqrt_pos.mpr (div_pos hBp (by positivity)))
      have hhT_le1 : |hT| ≤ 1 := by
        rw [abs_of_pos hhT_pos]
        exact le_trans (min_le_left _ _) (by norm_num)
      have hhT_sq : hT ^ 2 ≤ B / (4 * (|A| + 1)) := by
        calc hT ^ 2 ≤ (Real.sqrt (B / (4 * (|A| + 1)))) ^ 2 := by
              have hle := min_le_right (1 / 2) (Real.sqrt (B / (4 * (|A| + 1))))
              nlinarith [Real.sqrt_nonneg (B / (4 * (|A| + 1)))]
          _ = B / (4 * (|A| + 1)) := Real.sq_sqrt (le_of_lt (div_pos hBp (by positivity)))
      have hAhT : 6 * A * hT ^ 2 < 2 * B := by
        have h1 : A ≤ |A| + 1 := by linarith [le_abs_self A]
        have h2 : 6 * A * hT ^ 2 ≤ 6 * (|A| + 1) * (B / (4 * (|A| + 1))) := by
          calc 6 * A * hT ^ 2 ≤ 6 * (|A| + 1) * hT ^ 2 := by nlinarith [sq_nonneg hT]
            _ ≤ 6 * (|A| + 1) * (B / (4 * (|A| + 1))) :=
                mul_le_mul_of_nonneg_left hhT_sq (by positivity)
        have h3 : 6 * (|A| + 1) * (B / (4 * (|A| + 1))) = 3 * B / 2 := by
          have hne : |A| + 1 ≠ 0 := by positivity
          field_simp; ring
        linarith
      have htest := hTq_test (-(2 * B * hT ^ 2)) (4 * B * hT) hT hhT_le1
      have hid : ((6 * (16 * a + 4 * b + 0) * hT ^ 2 + (-4 * b - 2 * 0)) * (-(2 * B * hT ^ 2)) ^ 2 +
          4 * (-4 * b - 2 * 0) * hT * (-(2 * B * hT ^ 2)) * (4 * B * hT) +
          ((-4 * b - 2 * 0) * hT ^ 2 + 6 * 0) * (4 * B * hT) ^ 2) =
          4 * B ^ 2 * hT ^ 4 * (6 * A * hT ^ 2 - 3 * B) := by
        dsimp [A, B]; ring
      rw [hid] at htest
      have hpos_fac : 0 < 4 * B ^ 2 * hT ^ 4 := by positivity
      nlinarith
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hb_lt : b < 0 := by linarith
    have hcb_pos : 0 < c - b := by linarith
    set A := 16 * a + 4 * b + c
    set B := -4 * b - 2 * c
    have hBp : 0 < B := by dsimp [B]; linarith
    have hA_ge_c : c ≤ A := by
      have h1 : 0 ≤ 8 * (c - b) * (A - c) := by
        calc 8 * (c - b) * (A - c)
            = 16 * (8 * a * (c - b) - 3 * b ^ 2) + 16 * (-b) * (-b - 2 * c) := by
                dsimp [A]; ring
          _ ≥ 0 := by nlinarith
      nlinarith
    have hAp : 0 < A := lt_of_lt_of_le hcp hA_ge_c
    set w : ℝ := Real.sqrt (c / A)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (div_pos hcp hAp)
    have hw_sq : w ^ 2 = c / A := Real.sq_sqrt (le_of_lt (div_pos hcp hAp))
    have hw_le1 : w ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one hAp).mpr hA_ge_c)
    set hT : ℝ := Real.sqrt w
    have hhT_pos : 0 < hT := Real.sqrt_pos.mpr hw_pos
    have hhT_sq : hT ^ 2 = w := Real.sq_sqrt (le_of_lt hw_pos)
    have hhT_le1 : |hT| ≤ 1 := by
      rw [abs_of_pos hhT_pos, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hw_le1
    set M_TT := 6 * A * hT ^ 2 + B
    set M_Tq := 4 * B * hT
    set M_qq := B * hT ^ 2 + 6 * c
    have hM_TT_pos : 0 < M_TT := by dsimp [M_TT]; positivity
    have htest := hTq_test (-M_Tq) (2 * M_TT) hT hhT_le1
    have hid_disc : M_TT * (-M_Tq) ^ 2 + M_Tq * (-M_Tq) * (2 * M_TT) + M_qq * (2 * M_TT) ^ 2 =
        M_TT * (4 * M_TT * M_qq - M_Tq ^ 2) := by ring
    dsimp [M_TT, M_Tq, M_qq, A, B] at hid_disc htest
    have hdisc_nn : 0 ≤ 4 * (6 * A * hT ^ 2 + B) * (B * hT ^ 2 + 6 * c) - (4 * B * hT) ^ 2 := by
      dsimp [A, B]; nlinarith
    have hdisc_w : 4 * (6 * A * hT ^ 2 + B) * (B * hT ^ 2 + 6 * c) - (4 * B * hT) ^ 2 =
        12 * (2 * A * B * w ^ 2 + (12 * A * c - B ^ 2) * w + 2 * B * c) := by
      have hw4 : hT ^ 4 = w ^ 2 := by calc hT ^ 4 = (hT ^ 2) ^ 2 := by ring
        _ = w ^ 2 := by rw [hhT_sq]
      calc 4 * (6 * A * hT ^ 2 + B) * (B * hT ^ 2 + 6 * c) - (4 * B * hT) ^ 2
          = 12 * (2 * A * B * hT ^ 4 + (12 * A * c - B ^ 2) * hT ^ 2 + 2 * B * c) := by ring
        _ = 12 * (2 * A * B * w ^ 2 + (12 * A * c - B ^ 2) * w + 2 * B * c) := by
            rw [hw4, hhT_sq]
    rw [hdisc_w, hw_sq] at hdisc_nn
    have hA_ne : A ≠ 0 := ne_of_gt hAp
    set rAC := Real.sqrt (A * c)
    have hrAC_pos : 0 < rAC := Real.sqrt_pos.mpr (mul_pos hAp hcp)
    have hrAC_sq : rAC ^ 2 = A * c := Real.sq_sqrt (le_of_lt (mul_pos hAp hcp))
    have hAw : A * w = rAC := by
      dsimp [w, rAC]
      have h1 : A = Real.sqrt (A ^ 2) := (Real.sqrt_sq (le_of_lt hAp)).symm
      calc A * Real.sqrt (c / A) = Real.sqrt (A ^ 2) * Real.sqrt (c / A) := by rw [← h1]
        _ = Real.sqrt (A ^ 2 * (c / A)) := (Real.sqrt_mul (sq_nonneg A) _).symm
        _ = Real.sqrt (A * c) := by congr 1; field_simp
    have hAc_cancel : 2 * A * B * (c / A) = 2 * B * c := by
      field_simp
    rw [hAc_cancel] at hdisc_nn
    have hmulA : 0 ≤ A * (12 * (2 * B * c + (12 * A * c - B ^ 2) * w + 2 * B * c)) :=
      mul_nonneg (le_of_lt hAp) hdisc_nn
    have hfacA : A * (12 * (2 * B * c + (12 * A * c - B ^ 2) * w + 2 * B * c)) =
        12 * rAC * (6 * rAC - B) * (2 * rAC + B) := by
      calc A * (12 * (2 * B * c + (12 * A * c - B ^ 2) * w + 2 * B * c))
          = 12 * (4 * B * (A * c) + (12 * (A * c) - B ^ 2) * (A * w)) := by ring
        _ = 12 * (4 * B * rAC ^ 2 + (12 * rAC ^ 2 - B ^ 2) * rAC) := by rw [← hrAC_sq, hAw]
        _ = 12 * rAC * (6 * rAC - B) * (2 * rAC + B) := by ring
    rw [hfacA] at hmulA
    have hpos2 : 0 < 12 * rAC * (2 * rAC + B) := by positivity
    have h6_ge : B ≤ 6 * rAC := by
      by_contra hlt
      have hneg : 6 * rAC - B < 0 := by linarith
      have : 12 * rAC * (6 * rAC - B) * (2 * rAC + B) < 0 := by
        calc 12 * rAC * (6 * rAC - B) * (2 * rAC + B)
            = (12 * rAC * (2 * rAC + B)) * (6 * rAC - B) := by ring
          _ < 0 := mul_neg_of_pos_of_neg hpos2 hneg
      linarith
    have h36 : B ^ 2 ≤ 36 * A * c := by
      have hB_nn : 0 ≤ B := le_of_lt hBp
      calc B ^ 2 ≤ (6 * rAC) ^ 2 := sq_le_sq' (by linarith) h6_ge
        _ = 36 * rAC ^ 2 := by ring
        _ = 36 * A * c := by rw [hrAC_sq]; ring
    have hid16 : 36 * A * c - B ^ 2 = 16 * (36 * a * c - (b ^ 2 - 8 * b * c - 2 * c ^ 2)) := by
      dsimp [A, B]; ring
    linarith

/-! ### 5. Polyconvexity of `E_t ∘ symPart` for `t ∈ [1 / 2, 2 / 3]` and sharp `SPC` / `PCS` -/

private def cofBilin (X₀ V : Mat2) : ℝ :=
  X₀ 0 0 * V 1 1 + X₀ 1 1 * V 0 0 - X₀ 0 1 * V 1 0 - X₀ 1 0 * V 0 1

private def extremeMu (t : ℝ) (X₀ : Mat2) : ℝ :=
  ((3 * t - 1) * (3 * t - 2) * divTrace X₀ ^ 2 + (3 * t - 2) * shearSq X₀) / 2

private def extremeSubgradAffine (t : ℝ) (X₀ : Mat2) (p : Mat2 × ℝ) : ℝ :=
  extremeSymStrainQuarticLift t X₀ +
    extremeLiftDeriv t X₀ (p.1 - X₀) +
    extremeMu t X₀ * (p.2 - X₀.det - cofBilin X₀ (p.1 - X₀))

private lemma extremeSubgradAffine_convexOn (t : ℝ) (X₀ : Mat2) :
    ConvexOn ℝ Set.univ (extremeSubgradAffine t X₀) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨X₁, d₁⟩ _ ⟨X₂, d₂⟩ _ α β hα hβ hαβ
  have hβ_eq : β = 1 - α := by linarith
  have heq : extremeSubgradAffine t X₀ (α • (X₁, d₁) + β • (X₂, d₂)) =
      α • extremeSubgradAffine t X₀ (X₁, d₁) + β • extremeSubgradAffine t X₀ (X₂, d₂) := by
    dsimp only [extremeSubgradAffine, extremeLiftDeriv, cofBilin, divTrace, shearDot, shearDiag,
      shearOff, Prod.smul_mk, Prod.mk_add_mk]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hβ_eq]
    ring
  exact le_of_eq heq

private lemma extremeSubgradAffine_self (t : ℝ) (X : Mat2) :
    extremeSubgradAffine t X (X, X.det) = extremeSymStrainQuarticLift t X := by
  simp [extremeSubgradAffine, extremeLiftDeriv, cofBilin, divTrace, shearDot, shearDiag, shearOff]

private lemma extremeSubgradAffine_le_on_det {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3)
    (X₀ X : Mat2) :
    extremeSubgradAffine t X₀ (X, X.det) ≤ extremeSymStrainQuarticLift t X := by
  have hcert := polyconvex_extremeLift_subgradient_nonneg ht₁ ht₂
    (divTrace X₀) (divTrace X - divTrace X₀)
    (shearDiag X₀) (shearOff X₀)
    (shearDiag X - shearDiag X₀) (shearOff X - shearOff X₀)
    ((curlSkew X - curlSkew X₀) / 2)
  dsimp only at hcert
  have hid : 16 * (extremeSymStrainQuarticLift t X - extremeSubgradAffine t X₀ (X, X.det)) =
      ((3 * t - 1) * (2 * t - 1) * (divTrace X₀ + (divTrace X - divTrace X₀)) ^ 4 +
        2 * (3 * t - 1) * (divTrace X₀ + (divTrace X - divTrace X₀)) ^ 2 *
          ((shearDiag X₀ + (shearDiag X - shearDiag X₀)) ^ 2 +
           (shearOff X₀ + (shearOff X - shearOff X₀)) ^ 2) +
        (1 - t) * ((shearDiag X₀ + (shearDiag X - shearDiag X₀)) ^ 2 +
           (shearOff X₀ + (shearOff X - shearOff X₀)) ^ 2) ^ 2) -
      ((3 * t - 1) * (2 * t - 1) * divTrace X₀ ^ 4 +
        2 * (3 * t - 1) * divTrace X₀ ^ 2 * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) +
        (1 - t) * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) ^ 2) -
      ((4 * (3 * t - 1) * (2 * t - 1) * divTrace X₀ ^ 3 +
          4 * (3 * t - 1) * divTrace X₀ * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2)) *
            (divTrace X - divTrace X₀) +
        (4 * (3 * t - 1) * divTrace X₀ ^ 2 + 4 * (1 - t) * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2)) *
          (shearDiag X₀ * (shearDiag X - shearDiag X₀) +
           shearOff X₀ * (shearOff X - shearOff X₀))) -
      ((8 * (3 * t - 1) * (3 * t - 2) * divTrace X₀ ^ 2 +
          8 * (3 * t - 2) * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2)) / 4) *
        ((divTrace X - divTrace X₀) ^ 2 -
          ((shearDiag X - shearDiag X₀) ^ 2 + (shearOff X - shearOff X₀) ^ 2) +
          4 * ((curlSkew X - curlSkew X₀) / 2) ^ 2) := by
    rw [extremeSymStrainQuarticLift_eq_coords t X]
    unfold extremeSubgradAffine
    rw [extremeSymStrainQuarticLift_eq_coords t X₀]
    simp only [extremeLiftDeriv, extremeMu, cofBilin, divTrace, curlSkew, shearSq, shearDot,
      shearDiag, shearOff, Matrix.det_fin_two, Matrix.sub_apply]
    ring
  linarith

private lemma subgrad_coercive_scalar_bound {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3)
    (trX zX₁ zX₂ tr₀ z₀₁ z₀₂ K : ℝ) (hK : 0 ≤ K) :
    8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) * K -
      2 * ((2 * t - 1) * (trX - tr₀) ^ 2 + (1 - t) * ((zX₁ - z₀₁) ^ 2 + (zX₂ - z₀₂) ^ 2) +
        (3 * t - 1) * tr₀ * (trX - tr₀) + z₀₁ * (zX₁ - z₀₁) + z₀₂ * (zX₂ - z₀₂)) ^ 2 ≤
      2 * ((3 * t - 1) ^ 2 * trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2) ^ 2 +
        8 * K * (trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2) + 1024 * K ^ 2 := by
  set ht := trX - tr₀
  set hz₁ := zX₁ - z₀₁
  set hz₂ := zX₂ - z₀₂
  set R := ht ^ 2 + hz₁ ^ 2 + hz₂ ^ 2
  set MX := (3 * t - 1) ^ 2 * trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2
  set L₁ := (2 * t - 1) * ht ^ 2 + (1 - t) * (hz₁ ^ 2 + hz₂ ^ 2) +
    (3 * t - 1) * tr₀ * ht + z₀₁ * hz₁ + z₀₂ * hz₂
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hL1_simp : -L₁ = t * R - ((3 * t - 1) * trX * ht + zX₁ * hz₁ + zX₂ * hz₂) := by
    dsimp [L₁, R, ht, hz₁, hz₂]; ring
  have hB_le : (3 * t - 1) * trX * ht + zX₁ * hz₁ + zX₂ * hz₂ ≤ (t / 2) * R + MX / (2 * t) := by
    have ht_pos : 0 < t := by linarith
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hsq : 0 ≤ (t * ht - (3 * t - 1) * trX) ^ 2 +
        (t * hz₁ - zX₁) ^ 2 + (t * hz₂ - zX₂) ^ 2 := by positivity
    have hid : ((t * ht - (3 * t - 1) * trX) ^ 2 +
        (t * hz₁ - zX₁) ^ 2 + (t * hz₂ - zX₂) ^ 2) / (2 * t) =
        (t / 2) * R + MX / (2 * t) - ((3 * t - 1) * trX * ht + zX₁ * hz₁ + zX₂ * hz₂) := by
      dsimp [R, MX]; field_simp; ring
    have hdiv : 0 ≤ ((t * ht - (3 * t - 1) * trX) ^ 2 +
        (t * hz₁ - zX₁) ^ 2 + (t * hz₂ - zX₂) ^ 2) / (2 * t) :=
      div_nonneg hsq (by positivity)
    linarith
  have hMX_div : MX / (2 * t) ≤ MX := by
    have hMX_nn : 0 ≤ MX := by dsimp [MX]; positivity
    exact div_le_self hMX_nn (by linarith)
  have hR_lb : R / 4 - MX ≤ -L₁ := by
    rw [hL1_simp]
    have htR : (1 / 4 : ℝ) * R ≤ (t / 2) * R :=
      mul_le_mul_of_nonneg_right (by linarith) hR_nn
    linarith
  have h2L1_lb : R ^ 2 / 16 - 2 * MX ^ 2 ≤ 2 * L₁ ^ 2 := by
    by_cases hpos : 0 ≤ R / 4 - MX
    · have hsq_le : (R / 4 - MX) ^ 2 ≤ (-L₁) ^ 2 :=
        sq_le_sq' (by linarith) hR_lb
      have h1 : R ^ 2 / 16 - 2 * MX ^ 2 ≤ 2 * (R / 4 - MX) ^ 2 := by
        have := sq_nonneg (R / 4 - 2 * MX)
        linarith
      have h2 : (-L₁) ^ 2 = L₁ ^ 2 := by ring
      linarith
    · have h1 : R / 4 < MX := by linarith
      have hMX_nn : 0 ≤ MX := by dsimp [MX]; positivity
      have h2 : (R / 4) ^ 2 ≤ MX ^ 2 := sq_le_sq' (by linarith) (le_of_lt h1)
      have h2' : (R / 4) ^ 2 = R ^ 2 / 16 := by ring
      have h3 : 0 ≤ L₁ ^ 2 := sq_nonneg L₁
      linarith [sq_nonneg MX]
  have hmu_le : 8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) ≤
      8 * (trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2) + 8 * R := by
    have h23t_le : 8 * (2 - 3 * t) ≤ 4 := by linarith
    have h23t_nn : 0 ≤ 8 * (2 - 3 * t) := by linarith
    have h3t1_le : 3 * t - 1 ≤ 1 := by linarith
    have hsum_nn : 0 ≤ (3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2 := by
      have : 0 ≤ 3 * t - 1 := by linarith
      positivity
    have hstep1 : 8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) ≤
        4 * (tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) := by
      have htr : (3 * t - 1) * tr₀ ^ 2 ≤ 1 * tr₀ ^ 2 :=
        mul_le_mul_of_nonneg_right h3t1_le (sq_nonneg tr₀)
      calc 8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2)
          ≤ 4 * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) :=
            mul_le_mul_of_nonneg_right h23t_le hsum_nn
        _ ≤ 4 * (tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) := by linarith
    have htr0 : tr₀ ^ 2 ≤ 2 * trX ^ 2 + 2 * ht ^ 2 := by
      have : 2 * trX ^ 2 + 2 * ht ^ 2 - tr₀ ^ 2 = (trX + ht) ^ 2 := by dsimp [ht]; ring
      linarith [sq_nonneg (trX + ht)]
    have hz01 : z₀₁ ^ 2 ≤ 2 * zX₁ ^ 2 + 2 * hz₁ ^ 2 := by
      have : 2 * zX₁ ^ 2 + 2 * hz₁ ^ 2 - z₀₁ ^ 2 = (zX₁ + hz₁) ^ 2 := by dsimp [hz₁]; ring
      linarith [sq_nonneg (zX₁ + hz₁)]
    have hz02 : z₀₂ ^ 2 ≤ 2 * zX₂ ^ 2 + 2 * hz₂ ^ 2 := by
      have : 2 * zX₂ ^ 2 + 2 * hz₂ ^ 2 - z₀₂ ^ 2 = (zX₂ + hz₂) ^ 2 := by dsimp [hz₂]; ring
      linarith [sq_nonneg (zX₂ + hz₂)]
    have hR_def : R = ht ^ 2 + hz₁ ^ 2 + hz₂ ^ 2 := rfl
    linarith
  have hmulK : 8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) * K ≤
      (8 * (trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2) + 8 * R) * K :=
    mul_le_mul_of_nonneg_right hmu_le hK
  have hRK : 8 * R * K - R ^ 2 / 16 ≤ 1024 * K ^ 2 := by
    have hidK : 1024 * K ^ 2 - (8 * R * K - R ^ 2 / 16) =
        (R / 4 - 16 * K) ^ 2 + 768 * K ^ 2 := by ring
    have hnnK : 0 ≤ (R / 4 - 16 * K) ^ 2 + 768 * K ^ 2 := by positivity
    linarith
  linarith

private lemma extremeSubgradAffine_bddAbove {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3)
    (p : Mat2 × ℝ) :
    BddAbove (Set.range fun X₀ : Mat2 => extremeSubgradAffine t X₀ p) := by
  let X := p.1
  let d := p.2
  let K : ℝ := |d - X.det|
  let MX : ℝ := (3 * t - 1) ^ 2 * divTrace X ^ 2 + shearDiag X ^ 2 + shearOff X ^ 2
  refine ⟨extremeSymStrainQuarticLift t X +
    (2 * MX ^ 2 + 8 * K * (divTrace X ^ 2 + shearDiag X ^ 2 + shearOff X ^ 2) +
      1024 * K ^ 2) / 16, ?_⟩
  rintro y ⟨X₀, rfl⟩
  have h2L1 : 2 * ((2 * t - 1) * (divTrace X - divTrace X₀) ^ 2 +
      (1 - t) * ((shearDiag X - shearDiag X₀) ^ 2 + (shearOff X - shearOff X₀) ^ 2) +
      (3 * t - 1) * divTrace X₀ * (divTrace X - divTrace X₀) +
      shearDiag X₀ * (shearDiag X - shearDiag X₀) +
      shearOff X₀ * (shearOff X - shearOff X₀)) ^ 2 ≤
      16 * (extremeSymStrainQuarticLift t X - extremeSubgradAffine t X₀ (X, X.det)) := by
    let tr₀ := divTrace X₀
    let ht := divTrace X - divTrace X₀
    let z₀₁ := shearDiag X₀
    let z₀₂ := shearOff X₀
    let hz₁ := shearDiag X - shearDiag X₀
    let hz₂ := shearOff X - shearOff X₀
    let hom := (curlSkew X - curlSkew X₀) / 2
    let hz_sq := hz₁ ^ 2 + hz₂ ^ 2
    let z₀_sq := z₀₁ ^ 2 + z₀₂ ^ 2
    let dot := z₀₁ * hz₁ + z₀₂ * hz₂
    let L₁ : ℝ := (2 * t - 1) * ht ^ 2 + (1 - t) * hz_sq + (3 * t - 1) * tr₀ * ht + dot
    have hid : 16 * (extremeSymStrainQuarticLift t X - extremeSubgradAffine t X₀ (X, X.det)) =
        2 * L₁ ^ 2 +
        (2 * ((ht * z₀₁ + (3 * t - 1) * tr₀ * hz₁ + t * ht * hz₁) ^ 2 +
             (ht * z₀₂ + (3 * t - 1) * tr₀ * hz₂ + t * ht * hz₂) ^ 2) +
        2 * (2 * t - 1) * (z₀₁ * hz₂ - z₀₂ * hz₁) ^ 2 +
        (2 * t - 1) * (1 - t) * (ht ^ 4 + hz_sq ^ 2) +
        (2 * t * (1 - t) + 2 * (2 * t - 1) ^ 2) * ht ^ 2 * hz_sq +
        (8 * (3 * t - 1) * (2 - 3 * t) * tr₀ ^ 2 + 8 * (2 - 3 * t) * z₀_sq) * hom ^ 2) := by
      dsimp only [L₁, tr₀, ht, z₀₁, z₀₂, hz₁, hz₂, hom, hz_sq, z₀_sq, dot]
      rw [extremeSymStrainQuarticLift_eq_coords t X]
      unfold extremeSubgradAffine
      rw [extremeSymStrainQuarticLift_eq_coords t X₀]
      simp only [extremeLiftDeriv, extremeMu, cofBilin, divTrace, curlSkew, shearSq, shearDot,
        shearDiag, shearOff, Matrix.det_fin_two, Matrix.sub_apply]
      ring
    have h2t1 : 0 ≤ 2 * t - 1 := by linarith
    have h1t : 0 ≤ 1 - t := by linarith
    have h3t1 : 0 ≤ 3 * t - 1 := by linarith
    have h23t : 0 ≤ 2 - 3 * t := by linarith
    have hz₀_nn : 0 ≤ z₀_sq := by dsimp [z₀_sq]; positivity
    have hhz_nn : 0 ≤ hz_sq := by dsimp [hz_sq]; positivity
    have hrest : 0 ≤ 2 * ((ht * z₀₁ + (3 * t - 1) * tr₀ * hz₁ + t * ht * hz₁) ^ 2 +
           (ht * z₀₂ + (3 * t - 1) * tr₀ * hz₂ + t * ht * hz₂) ^ 2) +
        2 * (2 * t - 1) * (z₀₁ * hz₂ - z₀₂ * hz₁) ^ 2 +
        (2 * t - 1) * (1 - t) * (ht ^ 4 + hz_sq ^ 2) +
        (2 * t * (1 - t) + 2 * (2 * t - 1) ^ 2) * ht ^ 2 * hz_sq +
        (8 * (3 * t - 1) * (2 - 3 * t) * tr₀ ^ 2 + 8 * (2 - 3 * t) * z₀_sq) * hom ^ 2 := by
      positivity
    linarith
  have haff_shift : extremeSubgradAffine t X₀ p =
      extremeSubgradAffine t X₀ (X, X.det) + extremeMu t X₀ * (d - X.det) := by
    dsimp [extremeSubgradAffine, X, d]
    ring
  have hmu_id : -16 * extremeMu t X₀ =
      8 * (2 - 3 * t) * ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) := by
    unfold extremeMu shearSq
    ring
  have hshift_le : 16 * (extremeMu t X₀ * (d - X.det)) ≤
      8 * (2 - 3 * t) *
        ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) * K := by
    have habs : -(d - X.det) ≤ K := neg_le_abs _
    have hnn : 0 ≤ 8 * (2 - 3 * t) *
        ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) := by
      have : 0 ≤ 2 - 3 * t := by linarith
      have : 0 ≤ 3 * t - 1 := by linarith
      positivity
    calc 16 * (extremeMu t X₀ * (d - X.det))
        = (-16 * extremeMu t X₀) * (-(d - X.det)) := by ring
      _ = 8 * (2 - 3 * t) *
            ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) *
            (-(d - X.det)) := by rw [hmu_id]
      _ ≤ 8 * (2 - 3 * t) *
            ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) * K :=
          mul_le_mul_of_nonneg_left habs hnn
  have hscal := subgrad_coercive_scalar_bound ht₁ ht₂
    (divTrace X) (shearDiag X) (shearOff X)
    (divTrace X₀) (shearDiag X₀) (shearOff X₀) K (abs_nonneg _)
  have h16 : 16 * extremeSubgradAffine t X₀ p ≤
      16 * extremeSymStrainQuarticLift t X +
        (2 * MX ^ 2 + 8 * K * (divTrace X ^ 2 + shearDiag X ^ 2 + shearOff X ^ 2) +
          1024 * K ^ 2) := by
    rw [haff_shift]
    dsimp only [MX]
    linarith
  linarith

/-- For every `t ∈ [1 / 2, 2 / 3]`, `extremeSymStrainQuarticLift t` is Ball-polyconvex on
`ℝ^{2×2}`. -/
theorem polyconvex_extremeSymStrainQuarticLift {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3) :
    Polyconvex (extremeSymStrainQuarticLift t) := by
  let g : Mat2 × ℝ → ℝ := fun p =>
    sSup (Set.range fun X₀ : Mat2 => extremeSubgradAffine t X₀ p)
  refine ⟨g, ⟨convex_univ, ?_⟩, fun X => ?_⟩
  · intro x _ y _ α β hα hβ hαβ
    dsimp [g]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro z ⟨X₀, rfl⟩
    have haff := (extremeSubgradAffine_convexOn t X₀).2 (Set.mem_univ x) (Set.mem_univ y) hα hβ hαβ
    have hx_le : extremeSubgradAffine t X₀ x ≤ g x :=
      le_csSup (extremeSubgradAffine_bddAbove ht₁ ht₂ x) ⟨X₀, rfl⟩
    have hy_le : extremeSubgradAffine t X₀ y ≤ g y :=
      le_csSup (extremeSubgradAffine_bddAbove ht₁ ht₂ y) ⟨X₀, rfl⟩
    simp only [smul_eq_mul] at haff ⊢
    nlinarith
  · apply le_antisymm
    · rw [← extremeSubgradAffine_self t X]
      exact le_csSup (extremeSubgradAffine_bddAbove ht₁ ht₂ (X, X.det)) ⟨X, rfl⟩
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro z ⟨X₀, rfl⟩
      exact extremeSubgradAffine_le_on_det ht₁ ht₂ X₀ X

/-- Sufficiency for `SymmetricPolyconvex`: whenever `SymStrainSRCRegion a b c` and
`0 ≤ 16 a + 4 b + c`, `symStrainQuartic a b c` is symmetrically polyconvex (`Polyconvex` of
`symStrainQuarticLift a b c`). -/
theorem srcRegion_and_nonneg_imp_symmetricPolyconvex {a b c : ℝ}
    (hsrc : SymStrainSRCRegion a b c) (h16 : 0 ≤ 16 * a + 4 * b + c) :
    SymmetricPolyconvex (symStrainQuartic a b c) := by
  change Polyconvex (symStrainQuarticLift a b c)
  by_cases hb2c : b + 2 * c ≤ 0
  · exact (convexSubcone_of_srcRegion_le hsrc hb2c).2.1
  · push Not at hb2c
    rcases hsrc with ⟨ha, hb, hc, h2bc, h3b2, _⟩
    have hb_neg : b < 0 := by
      by_contra hbn
      have hb0 : b = 0 := le_antisymm hb (not_lt.mp hbn)
      subst hb0; linarith
    have htr_pc : Polyconvex (symStrainQuarticLift 1 0 0) :=
      (convexOn_and_quasiconvex_of_ABC (a := 1) (b := 0) (c := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    by_cases hcb_le : c ≤ -b
    · have hcb_pos : 0 < c - b := by linarith
      set t : ℝ := -b / (c - b)
      set δ : ℝ := a - 3 * b ^ 2 / (8 * (c - b))
      have ht₁ : 1 / 2 ≤ t := by
        dsimp [t]; rw [le_div_iff₀ hcb_pos]; linarith
      have ht₂ : t ≤ 2 / 3 := by
        dsimp [t]; rw [div_le_iff₀ hcb_pos]; linarith
      have hδ : 0 ≤ δ := by
        dsimp [δ]; rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
      have hcomb := polyconvex_nonneg_comb hδ (le_of_lt hcb_pos) htr_pc
        (polyconvex_extremeSymStrainQuarticLift ht₁ ht₂)
      convert hcomb using 1
      ext X
      dsimp [extremeSymStrainQuarticLift, symStrainQuarticLift, symStrainQuartic, δ, t]
      have hcb_ne : c - b ≠ 0 := ne_of_gt hcb_pos
      field_simp; ring
    · push Not at hcb_le
      -- Here `-b < c ≤ -2 b` and `0 ≤ 16 a + 4 b + c`: decompose into `(Tr X)⁴`, `E_{1/2}`, and
      -- `symStrainQuarticLift (1/16) (-1/2) 1` (`= shearSq X ^ 2 / 16`):
      have hsh_pc : Polyconvex (symStrainQuarticLift (1 / 16) (-1 / 2) 1) :=
        (convexOn_and_quasiconvex_of_ABC (a := 1 / 16) (b := -1 / 2) (c := 1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
      have hehalf_pc : Polyconvex (extremeSymStrainQuarticLift (1 / 2)) :=
        polyconvex_extremeSymStrainQuarticLift (le_refl _) (by norm_num)
      have hpc1 := polyconvex_nonneg_comb
        (show 0 ≤ (16 * a + 4 * b + c) / 16 by linarith)
        (show 0 ≤ 2 * (-2 * b - c) by linarith)
        htr_pc hehalf_pc
      have hpc2 := polyconvex_nonneg_comb zero_le_one
        (show 0 ≤ 2 * (b + c) by linarith)
        hpc1 hsh_pc
      convert hpc2 using 1
      ext X
      rw [symStrainQuarticLift_eq_coords a b c X,
        symStrainQuarticLift_eq_coords 1 0 0 X,
        extremeSymStrainQuarticLift_eq_coords (1 / 2) X,
        symStrainQuarticLift_eq_coords (1 / 16) (-1 / 2) 1 X]
      ring

/-- Necessity of `0 ≤ 16 a + 4 b + c` for `PolyconvexAtSym (symStrainQuartic a b c)` whenever
`0 ≤ a`, proved via a two-step symmetric `(S, det S)`-Jensen witness around `(I₂, 1)`. -/
theorem polyconvexAtSym_imp_nonneg_at_id {a b c : ℝ} (ha : 0 ≤ a)
    (hpcs : PolyconvexAtSym (symStrainQuartic a b c)) :
    0 ≤ 16 * a + 4 * b + c := by
  by_contra hneg
  have hlt : 16 * a + 4 * b + c < 0 := lt_of_not_ge hneg
  rcases hpcs with ⟨F, ⟨g, hg, hFg⟩, hFS⟩
  set m : ℝ := -(16 * a + 4 * b + c)
  have hm_pos : 0 < m := by dsimp [m]; linarith
  set R : ℝ := 2 + (16 * a + 1) / m
  have hR_gt1 : 1 < R := by
    have hdiv_nn : 0 ≤ (16 * a + 1) / m := div_nonneg (by linarith) (le_of_lt hm_pos)
    dsimp [R]; linarith
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
  have hRp1 : 0 < R + 1 := by linarith
  let A₁ : Mat2 := !![2 * R / (R + 1), 0; 0, 0]
  let A₂ : Mat2 := !![0, 0; 0, 2 * R / (R + 1)]
  let A₃ : Mat2 := !![R, 0; 0, R]
  let I₂ : Mat2 := !![(1 : ℝ), 0; 0, 1]
  have hsym1 : IsSymMat2 A₁ := by rw [isSymMat2_iff]; rfl
  have hsym2 : IsSymMat2 A₂ := by rw [isSymMat2_iff]; rfl
  have hsym3 : IsSymMat2 A₃ := by rw [isSymMat2_iff]; rfl
  have hsymI : IsSymMat2 I₂ := by rw [isSymMat2_iff]; rfl
  have hdet1 : A₁.det = 0 := by simp [A₁, Matrix.det_fin_two]
  have hdet2 : A₂.det = 0 := by simp [A₂, Matrix.det_fin_two]
  have hdet3 : A₃.det = R ^ 2 := by simp [A₃, Matrix.det_fin_two]; ring
  have hdetI : I₂.det = 1 := by simp [I₂, Matrix.det_fin_two]
  -- Step 1: midpoint of `(A₁, 0)` and `(A₂, 0)`
  let Amid : Mat2 := !![R / (R + 1), 0; 0, R / (R + 1)]
  have hstep1 := hg.2 (Set.mem_univ (A₁, A₁.det)) (Set.mem_univ (A₂, A₂.det))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt1 : (1 / 2 : ℝ) • (A₁, A₁.det) + (1 / 2 : ℝ) • (A₂, A₂.det) = (Amid, 0) := by
    rw [hdet1, hdet2]
    refine Prod.ext ?_ (by simp)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₁, A₂, Amid] <;> ring
  rw [hpt1, ← hFg A₁, ← hFg A₂, hFS A₁ hsym1, hFS A₂ hsym2] at hstep1
  simp only [smul_eq_mul] at hstep1
  have hW1 : symStrainQuartic a b c A₁ = a * (2 * R / (R + 1)) ^ 4 := by
    simp [symStrainQuartic, A₁, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hW2 : symStrainQuartic a b c A₂ = a * (2 * R / (R + 1)) ^ 4 := by
    simp [symStrainQuartic, A₂, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hfrac_le : 2 * R / (R + 1) ≤ 2 := by
    rw [div_le_iff₀ hRp1]; linarith
  have hfrac_nn : 0 ≤ 2 * R / (R + 1) := by positivity
  have hpow4_le : (2 * R / (R + 1)) ^ 4 ≤ 16 := by
    have hsq_le : (2 * R / (R + 1)) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg ((2 * R / (R + 1)) ^ 2)]
  have hg_mid : g (Amid, 0) ≤ 16 * a := by
    rw [hW1, hW2] at hstep1
    nlinarith
  -- Step 2: convex combination of `(Amid, 0)` and `(A₃, R²)` with weights `(R² - 1)/R²` and `1/R²`
  set w₁ : ℝ := (R ^ 2 - 1) / R ^ 2
  set w₂ : ℝ := 1 / R ^ 2
  have hw₁ : 0 ≤ w₁ := div_nonneg (by nlinarith) (by positivity)
  have hw₂ : 0 ≤ w₂ := by positivity
  have hw12 : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    have hRne : R ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hR_pos)
    field_simp; ring
  have hstep2 := hg.2 (Set.mem_univ (Amid, (0 : ℝ))) (Set.mem_univ (A₃, A₃.det)) hw₁ hw₂ hw12
  have hpt2 : w₁ • (Amid, (0 : ℝ)) + w₂ • (A₃, A₃.det) = (I₂, I₂.det) := by
    rw [hdet3, hdetI]
    have hRne : R ≠ 0 := ne_of_gt hR_pos
    have hRp1_ne : R + 1 ≠ 0 := ne_of_gt hRp1
    refine Prod.ext ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Prod.smul_fst, Prod.fst_add, Amid, A₃, I₂, w₁, w₂,
          Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      · field_simp; ring
      · ring
      · ring
      · field_simp; ring
    · dsimp [w₁, w₂]; simp [hRne]
  rw [hpt2, ← hFg A₃, ← hFg I₂, hFS A₃ hsym3, hFS I₂ hsymI] at hstep2
  simp only [smul_eq_mul] at hstep2
  have hWI : symStrainQuartic a b c I₂ = -m := by
    simp only [symStrainQuartic, I₂, m, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hW3 : w₂ * symStrainQuartic a b c A₃ = -m * R ^ 2 := by
    dsimp [w₂]
    have h3 : symStrainQuartic a b c A₃ = -m * R ^ 4 := by
      simp only [symStrainQuartic, A₃, m, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [h3]
    have hRne : R ≠ 0 := ne_of_gt hR_pos
    field_simp
  have hw1_le1 : w₁ ≤ 1 := by linarith
  have hmid_bound : w₁ * g (Amid, 0) ≤ 16 * a := by
    calc w₁ * g (Amid, 0) ≤ w₁ * (16 * a) := mul_le_mul_of_nonneg_left hg_mid hw₁
      _ ≤ 1 * (16 * a) := mul_le_mul_of_nonneg_right hw1_le1 (by linarith)
      _ = 16 * a := one_mul _
  rw [hWI, hW3] at hstep2
  have hR_ge : 2 + (16 * a + 1) / m = R := rfl
  have hmR : m * R = 2 * m + 16 * a + 1 := by
    rw [← hR_ge]
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    field_simp; ring
  have hmR2 : m * R ^ 2 > m + 16 * a := by
    have hR2_gt_R : R < R ^ 2 := by nlinarith
    have : m * R < m * R ^ 2 := mul_lt_mul_of_pos_left hR2_gt_R hm_pos
    linarith
  linarith

end TruthMines.Results.MorreySymmetricStrainQuartic
