module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Cauchy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Finite-speed-of-propagation uniqueness on spacelike sublevel sets

A unified smooth-multiplier energy estimate on `ℝ⁴` for vector-valued wave
systems `A^{αβ}(x) ∂_α ∂_β w_k = O(|w| + |∂w|)` over a slab
`D = {x | x⁰ ∈ [t₀, T], φ(x) ≤ 0}`, where `{φ = 0}` is strictly spacelike
for `A` (`∂_0 φ > 0` and `A(dφ, dφ) < 0`).

Multiplying the standard energy current by `Real.smoothTransition (-φ(x) / λ)`
eliminates all lateral boundary terms; spatial divergence integrates to zero
by one-dimensional FTC over a coordinate box `[-R, R]³`. The boundary
coercivity inequality reduces to a three-line algebraic decomposition of `ξ`
along `dφ` and `{w_0 = 0}`.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section

/-- Elementary finite Cauchy--Schwarz inequality for real sums. -/
theorem sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.1 hs]; simp
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.2 (Nat.pos_of_ne_zero hs)
    have hnn : 0 ≤ ∑ i ∈ s, ((s.card : ℝ) * f i - ∑ j ∈ s, f j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ s, ((s.card : ℝ) * f i - ∑ j ∈ s, f j) ^ 2 =
        (s.card : ℝ) * ((s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
      have h1 : ∀ i ∈ s, ((s.card : ℝ) * f i - ∑ j ∈ s, f j) ^ 2 =
          (s.card : ℝ) ^ 2 * (f i) ^ 2 - 2 * (s.card : ℝ) * (∑ j ∈ s, f j) * f i +
            (∑ j ∈ s, f j) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hexp] at hnn
    linarith [nonneg_of_mul_nonneg_right hnn hpos]

abbrev Vec4 := EuclideanSpace ℝ (Fin 4)
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Pack a time coordinate and spatial vector into `Vec4`. -/
def pack4 (t : ℝ) (x : Vec3) : Vec4 := WithLp.toLp 2 (Fin.cons t x.ofLp)

/-- Spatial projection of `Vec4`. -/
def spacePart (y : Vec4) : Vec3 := WithLp.toLp 2 (fun i : Fin 3 => y i.succ)

@[simp] theorem pack4_zero (t : ℝ) (x : Vec3) : pack4 t x 0 = t := rfl
@[simp] theorem pack4_succ (t : ℝ) (x : Vec3) (i : Fin 3) : pack4 t x i.succ = x i := rfl
@[simp] theorem pack4_spacePart (y : Vec4) : pack4 (y 0) (spacePart y) = y := by
  ext a; cases a using Fin.cases <;> rfl
@[simp] theorem spacePart_pack4 (t : ℝ) (x : Vec3) : spacePart (pack4 t x) = x := by
  ext i; rfl

theorem pack4_contDiff : ContDiff ℝ ∞ (fun p : ℝ × Vec3 => pack4 p.1 p.2) := by
  let L : ℝ × Vec3 →ₗ[ℝ] Vec4 :=
    { toFun := fun p => pack4 p.1 p.2
      map_add' := fun p q => by ext a; cases a using Fin.cases <;> simp [pack4]
      map_smul' := fun r p => by ext a; cases a using Fin.cases <;> simp [pack4] }
  exact L.toContinuousLinearMap.contDiff

/-- Bilinear evaluation of a `4 × 4` real matrix on `Fin 4 → ℝ`. -/
def matQuad (A : Matrix (Fin 4) (Fin 4) ℝ) (ξ η : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, A a b * ξ a * η b

theorem matQuad_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm) (ξ η : Fin 4 → ℝ) :
    matQuad A ξ η = matQuad A η ξ := by
  unfold matQuad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun hA b) a
  simp only [Matrix.transpose_apply] at h
  rw [h]; ring

theorem matQuad_add_left (A : Matrix (Fin 4) (Fin 4) ℝ) (ξ₁ ξ₂ η : Fin 4 → ℝ) :
    matQuad A (ξ₁ + ξ₂) η = matQuad A ξ₁ η + matQuad A ξ₂ η := by
  simp only [matQuad, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem matQuad_add_right (A : Matrix (Fin 4) (Fin 4) ℝ) (ξ η₁ η₂ : Fin 4 → ℝ) :
    matQuad A ξ (η₁ + η₂) = matQuad A ξ η₁ + matQuad A ξ η₂ := by
  simp only [matQuad, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem matQuad_smul_left (A : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (ξ η : Fin 4 → ℝ) :
    matQuad A (c • ξ) η = c * matQuad A ξ η := by
  simp only [matQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem matQuad_smul_right (A : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (ξ η : Fin 4 → ℝ) :
    matQuad A ξ (c • η) = c * matQuad A ξ η := by
  simp only [matQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Algebraic boundary coercivity for the standard wave energy current across
any spacelike hypersurface `{φ = const}` (`dφ 0 > 0`, `A(dφ, dφ) < 0`) for any
symmetric matrix `A` with positive-definite spatial block. -/
theorem boundary_flux_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm)
    (hpos : ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, A i.succ j.succ * v i * v j)
    {dφ : Fin 4 → ℝ} (hd0 : 0 < dφ 0) (hdneg : matQuad A dφ dφ < 0) (ξ : Fin 4 → ℝ) :
    0 ≤ (1 / 2 : ℝ) * dφ 0 * matQuad A ξ ξ - ξ 0 * matQuad A dφ ξ := by
  let t : ℝ := ξ 0 / dφ 0
  let w : Fin 4 → ℝ := ξ - t • dφ
  have hw0 : w 0 = 0 := by simp [w, t, div_mul_cancel₀ _ hd0.ne']
  have hξ : ξ = t • dφ + w := by simp [w]
  have hww : 0 ≤ matQuad A w w := by
    have hsum : matQuad A w w =
        ∑ i : Fin 3, ∑ j : Fin 3, A i.succ j.succ * w i.succ * w j.succ := by
      simp [matQuad, Fin.sum_univ_succ, hw0]
    rw [hsum]
    exact hpos (fun i => w i.succ)
  have hquad : matQuad A ξ ξ = t ^ 2 * matQuad A dφ dφ + 2 * t * matQuad A dφ w + matQuad A w w := by
    rw [hξ, matQuad_add_left, matQuad_add_right, matQuad_add_right,
        matQuad_smul_left, matQuad_smul_right, matQuad_smul_left, matQuad_smul_right,
        matQuad_symm hA w dφ]
    ring
  have hcross : matQuad A dφ ξ = t * matQuad A dφ dφ + matQuad A dφ w := by
    rw [hξ, matQuad_add_right, matQuad_smul_right]
  have hξ0 : ξ 0 = t * dφ 0 := by simp [t, div_mul_cancel₀ _ hd0.ne']
  rw [hquad, hcross, hξ0]
  have hid : (1 / 2 : ℝ) * dφ 0 * (t ^ 2 * matQuad A dφ dφ + 2 * t * matQuad A dφ w + matQuad A w w) -
      t * dφ 0 * (t * matQuad A dφ dφ + matQuad A dφ w) =
      (1 / 2 : ℝ) * dφ 0 * (t ^ 2 * (-matQuad A dφ dφ) + matQuad A w w) := by ring
  rw [hid]
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (sq_nonneg t) (neg_nonneg.2 hdneg.le)) hww)

/-- Energy density identity for any symmetric matrix `A`. -/
theorem energy_density_eq {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm) (ξ : Fin 4 → ℝ) :
    (1 / 2 : ℝ) * matQuad A ξ ξ - ξ 0 * (∑ b : Fin 4, A 0 b * ξ b) =
      (1 / 2 : ℝ) * ((-A 0 0) * (ξ 0) ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3, A i.succ j.succ * ξ i.succ * ξ j.succ) := by
  have h1 : matQuad A ξ ξ = A 0 0 * (ξ 0) ^ 2 +
      2 * ξ 0 * (∑ j : Fin 3, A 0 j.succ * ξ j.succ) +
      ∑ i : Fin 3, ∑ j : Fin 3, A i.succ j.succ * ξ i.succ * ξ j.succ := by
    simp only [matQuad, Fin.sum_univ_succ]
    have hsym (i : Fin 3) : A i.succ 0 = A 0 i.succ := by
      have h := congrFun (congrFun hA 0) i.succ
      simpa [Matrix.transpose_apply] using h
    have hsum : (∑ i : Fin 3, A i.succ 0 * ξ i.succ * ξ 0) =
        ξ 0 * ∑ j : Fin 3, A 0 j.succ * ξ j.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hsym i]; ring
    have hsum2 : (∑ j : Fin 3, A 0 j.succ * ξ 0 * ξ j.succ) =
        ξ 0 * ∑ j : Fin 3, A 0 j.succ * ξ j.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc ∑ a : Fin 4, ∑ b : Fin 4, A a b * ξ a * ξ b
        = (∑ b : Fin 4, A 0 b * ξ 0 * ξ b) +
            ∑ i : Fin 3, ∑ b : Fin 4, A i.succ b * ξ i.succ * ξ b := Fin.sum_univ_succ _
      _ = (A 0 0 * ξ 0 * ξ 0 + ∑ j : Fin 3, A 0 j.succ * ξ 0 * ξ j.succ) +
            ∑ i : Fin 3, (A i.succ 0 * ξ i.succ * ξ 0 +
              ∑ j : Fin 3, A i.succ j.succ * ξ i.succ * ξ j.succ) := by
          rw [Fin.sum_univ_succ]
          congr 1
      _ = A 0 0 * (ξ 0) ^ 2 + 2 * ξ 0 * ∑ j : Fin 3, A 0 j.succ * ξ j.succ +
            ∑ i : Fin 3, ∑ j : Fin 3, A i.succ j.succ * ξ i.succ * ξ j.succ := by
          rw [Finset.sum_add_distrib, hsum, hsum2]; ring
  have h2 : ∑ b : Fin 4, A 0 b * ξ b = A 0 0 * ξ 0 + ∑ j : Fin 3, A 0 j.succ * ξ j.succ := by
    simp [Fin.sum_univ_succ]
  rw [h1, h2]; ring

/-- Partial derivative along coordinate `a : Fin 4` in `Vec4`. -/
def partialDeriv (f : Vec4 → ℝ) (a : Fin 4) (x : Vec4) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single a 1)

theorem partialDeriv_eq_chartJet (f : Vec4 → ℝ) (a : Fin 4) (x : Vec4) :
    partialDeriv f a x = Analysis.HyperbolicPDE.Quasilinear.chartJet f x a := rfl

theorem hasDerivAt_pack4_time (t : ℝ) (x : Vec3) :
    HasDerivAt (fun s : ℝ => pack4 s x) (EuclideanSpace.single 0 1) t := by
  have h : (fun s : ℝ => pack4 s x) = fun s => pack4 0 x + s • EuclideanSpace.single 0 (1 : ℝ) := by
    ext s a; cases a using Fin.cases <;> simp [pack4, EuclideanSpace.single]
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add (pack4 0 x)

theorem partialDeriv_time_eq_deriv {f : Vec4 → ℝ} {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f (pack4 t x)) :
    partialDeriv f 0 (pack4 t x) = deriv (fun s : ℝ => f (pack4 s x)) t := by
  exact (hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pack4_time t x)).deriv.symm

theorem partialDeriv_space_eq_fderiv {f : Vec4 → ℝ} {t : ℝ} {x : Vec3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f (pack4 t x)) :
    partialDeriv f i.succ (pack4 t x) =
      fderiv ℝ (fun y : Vec3 => f (pack4 t y)) x (EuclideanSpace.single i 1) := by
  let L : Vec3 →ₗ[ℝ] Vec4 :=
    { toFun := fun y => pack4 0 y
      map_add' := fun y z => by ext a; cases a using Fin.cases <;> simp [pack4]
      map_smul' := fun r y => by ext a; cases a using Fin.cases <;> simp [pack4] }
  have heq : (fun y : Vec3 => pack4 t y) = fun y => pack4 t 0 + L y := by
    ext y a; cases a using Fin.cases <;> simp [pack4, L]
  have hL : HasFDerivAt (fun y : Vec3 => pack4 t y) L.toContinuousLinearMap x := by
    rw [heq]; exact L.toContinuousLinearMap.hasFDerivAt.const_add (pack4 t 0)
  have hcomp := (hf.hasFDerivAt.comp x hL).fderiv
  have hsingle : L (EuclideanSpace.single i 1) = EuclideanSpace.single i.succ (1 : ℝ) := by
    ext a; cases a using Fin.cases <;> simp [pack4, L, EuclideanSpace.single, Pi.single_apply]
  have := congrArg (fun T => T (EuclideanSpace.single i 1)) hcomp
  change fderiv ℝ f (pack4 t x) (EuclideanSpace.single i.succ 1) =
    fderiv ℝ (f ∘ pack4 t) x (EuclideanSpace.single i 1)
  simpa [ContinuousLinearMap.comp_apply, hsingle] using this.symm

/-- Coordinatewise symmetry of second partial derivatives for `C²` functions. -/
theorem partialDeriv_comm {f : Vec4 → ℝ} {x : Vec4} (hf : ContDiffAt ℝ 2 f x) (a b : Fin 4) :
    partialDeriv (partialDeriv f b) a x = partialDeriv (partialDeriv f a) b x := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (partialDeriv f b) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) x) :=
    (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt (x := fderiv ℝ f x)).comp
      x hfd_diff.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (partialDeriv f a) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) x) :=
    (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt (x := fderiv ℝ f x)).comp
      x hfd_diff.hasFDerivAt).fderiv
  change fderiv ℝ (partialDeriv f b) x (EuclideanSpace.single a 1) =
    fderiv ℝ (partialDeriv f a) x (EuclideanSpace.single b 1)
  rw [h1, h2]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)

theorem partialDeriv_add {f g : Vec4 → ℝ} {x : Vec4} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : Fin 4) :
    partialDeriv (fun y => f y + g y) a x = partialDeriv f a x + partialDeriv g a x := by
  rw [partialDeriv, fderiv_fun_add hf hg]; rfl

theorem partialDeriv_mul {f g : Vec4 → ℝ} {x : Vec4} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : Fin 4) :
    partialDeriv (fun y => f y * g y) a x = partialDeriv f a x * g x + f x * partialDeriv g a x := by
  rw [partialDeriv, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]
  ring

theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {x : Vec4}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (a : Fin 4) :
    partialDeriv (fun y => ∑ i ∈ s, f i y) a x = ∑ i ∈ s, partialDeriv (f i) a x := by
  simp [partialDeriv, fderiv_fun_sum hf]

theorem partialDeriv_contDiffOn {f : Vec4 → ℝ} {U : Set Vec4} (oU : IsOpen U) {n : ℕ∞ω}
    (hf : ContDiffOn ℝ (n + 1) f U) (a : Fin 4) :
    ContDiffOn ℝ n (partialDeriv f a) U :=
  ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen oU (by simp)))

/-- Uniform coercivity constant for a continuous family of Lorentzian inverse
metrics on a compact set. -/
theorem exists_uniform_coercivity {K : Set Vec4} (hK : IsCompact K)
    {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hcont : ∀ a b, ContinuousOn (fun x => A x a b) K)
    (htime : ∀ x ∈ K, A x 0 0 < 0)
    (hspace : ∀ x ∈ K, ∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3, A x i.succ j.succ * v i * v j) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ K, ∀ ξ : Fin 4 → ℝ,
      c₀ * (∑ a : Fin 4, (ξ a) ^ 2) ≤
        (-A x 0 0) * (ξ 0) ^ 2 +
          ∑ i : Fin 3, ∑ j : Fin 3, A x i.succ j.succ * ξ i.succ * ξ j.succ := by
  let S : Set (Vec4 × (Fin 4 → ℝ)) := K ×ˢ {ξ | ∑ a : Fin 4, (ξ a) ^ 2 = 1}
  have hS_unit : IsCompact {ξ : Fin 4 → ℝ | ∑ a : Fin 4, (ξ a) ^ 2 = 1} := by
    have hbd : Bornology.IsBounded {ξ : Fin 4 → ℝ | ∑ a : Fin 4, (ξ a) ^ 2 = 1} := by
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun ξ hξ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro a
      have hle : (ξ a) ^ 2 ≤ ∑ b : Fin 4, (ξ b) ^ 2 :=
        Finset.single_le_sum (fun b _ => sq_nonneg (ξ b)) (Finset.mem_univ a)
      rw [hξ] at hle
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    exact IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (isClosed_eq (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2) continuous_const)
      fun ξ hξ a _ => by
        have hle : (ξ a) ^ 2 ≤ 1 := (Finset.single_le_sum (fun b _ => sq_nonneg (ξ b)) (Finset.mem_univ a)).trans_eq hξ
        exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  let q : Vec4 × (Fin 4 → ℝ) → ℝ := fun p =>
    (-A p.1 0 0) * (p.2 0) ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, A p.1 i.succ j.succ * p.2 i.succ * p.2 j.succ
  have hq_cont : ContinuousOn q S := by
    refine ((ContinuousOn.neg ((hcont 0 0).comp continuousOn_fst (fun _ h => h.1))).mul
      (((continuous_apply 0).comp continuous_snd).continuousOn.pow 2)).add ?_
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (((hcont i.succ j.succ).comp continuousOn_fst (fun _ h => h.1)).mul
      ((continuous_apply i.succ).comp continuous_snd).continuousOn).mul
      ((continuous_apply j.succ).comp continuous_snd).continuousOn
  have hq_pos : ∀ p ∈ S, 0 < q p := by
    rintro ⟨x, ξ⟩ ⟨hx, hξ⟩
    have h1 : 0 ≤ (-A x 0 0) * (ξ 0) ^ 2 :=
      mul_nonneg (neg_nonneg.2 (htime x hx).le) (sq_nonneg _)
    by_cases hv : (fun i : Fin 3 => ξ i.succ) = 0
    · have h0 : (ξ 0) ^ 2 = 1 := by
        have hξ' : ∑ a : Fin 4, (ξ a) ^ 2 = 1 := hξ
        rw [Fin.sum_univ_succ] at hξ'
        have hsum0 : ∑ i : Fin 3, (ξ i.succ) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have := congrFun hv i; simp [this]
        linarith
      have hsp : ∑ i : Fin 3, ∑ j : Fin 3, A x i.succ j.succ * ξ i.succ * ξ j.succ = 0 := by
        simp [congrFun hv]
      simp only [q, h0, hsp, mul_one, add_zero]; exact neg_pos.2 (htime x hx)
    · exact add_pos_of_nonneg_of_pos h1 (hspace x hx (fun i => ξ i.succ) hv)
  by_cases hSne : S.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod hS_unit).exists_isMinOn hSne hq_cont
    refine ⟨q p₀, hq_pos p₀ hp₀, fun x hx ξ => ?_⟩
    by_cases hzero : ∑ a : Fin 4, (ξ a) ^ 2 = 0
    · have hall : ∀ a, ξ a = 0 := fun a =>
        sq_eq_zero_iff.1 (le_antisymm
          ((Finset.single_le_sum (fun b _ => sq_nonneg (ξ b)) (Finset.mem_univ a)).trans_eq hzero)
          (sq_nonneg _))
      simp [hall]
    · have hpos_s : 0 < ∑ a : Fin 4, (ξ a) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hzero)
      let r := Real.sqrt (∑ a : Fin 4, (ξ a) ^ 2)
      have hr : 0 < r := Real.sqrt_pos.2 hpos_s
      let η : Fin 4 → ℝ := fun a => ξ a / r
      have hη : ∑ a : Fin 4, (η a) ^ 2 = 1 := by
        have : ∑ a : Fin 4, (ξ a / r) ^ 2 = (∑ a : Fin 4, (ξ a) ^ 2) / r ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [this, Real.sq_sqrt hpos_s.le, div_self hpos_s.ne']
      have hscale : q (x, ξ) = r ^ 2 * q (x, η) := by
        simp only [q, η, mul_add, Finset.mul_sum]
        congr 1
        · field_simp [hr.ne']
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            field_simp [hr.ne']
      have hmul := mul_le_mul_of_nonneg_left (show q p₀ ≤ q (x, η) from hmin ⟨hx, hη⟩) (sq_nonneg r)
      rw [← hscale, Real.sq_sqrt hpos_s.le] at hmul
      linarith
  · exact ⟨1, one_pos, fun x hx _ =>
      (hSne ⟨(x, fun a => if a = 0 then 1 else 0), hx, by simp [Fin.sum_univ_succ]⟩).elim⟩

/-- Exact 1D FTC vanishing for a `C¹` function on `ℝ³` supported strictly inside `(-R, R)³`. -/
theorem integral_partial_box_zero {R : ℝ} (hR : 0 < R) (i : Fin 3) {f : Vec3 → ℝ}
    (hU : ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      DifferentiableAt ℝ f x ∧ ContinuousAt (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x)
    (hsupp : ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → (∃ j : Fin 3, |x j| = R) → f x = 0) :
    ∫ x in {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R},
      fderiv ℝ f x (EuclideanSpace.single i 1) = 0 := by
  let e : Vec3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let g : (Fin 3 → ℝ) → ℝ := f ∘ e.symm
  let cube : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Icc (-R) R
  have hset : e ⁻¹' cube = {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R} := by
    ext x; simp only [mem_preimage, cube, mem_univ_pi, mem_ofPred_eq, mem_Icc]; rfl
  have hbox_mem {y : Fin 3 → ℝ} (hy : y ∈ cube) :
      ∀ j : Fin 3, e.symm y j ∈ Icc (-R) R := fun j => hy j (mem_univ j)
  have hderiv (y : Fin 3 → ℝ) (hy : y ∈ cube) :
      fderiv ℝ f (e.symm y) (EuclideanSpace.single i 1) =
        deriv (fun s : ℝ => g (Function.update y i s)) (y i) := by
    have hupd : HasDerivAt (fun s : ℝ => Function.update y i s) (Pi.single i 1) (y i) := by
      have heq_u : (fun s : ℝ => Function.update y i s) =
          fun s : ℝ => y + (s - y i) • Pi.single i (1 : ℝ) := by
        ext s j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
      rw [heq_u]
      simpa using (((hasDerivAt_id (y i)).sub_const (y i)).smul_const
        (Pi.single i (1 : ℝ) : Fin 3 → ℝ)).const_add y
    have hlin := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt (x := y)
    have hcomp_fd : HasFDerivAt g
        ((fderiv ℝ f (e.symm y)).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap)
        (Function.update y i (y i)) := by
      rw [Function.update_eq_self]
      exact (hU _ (hbox_mem hy)).1.hasFDerivAt.comp y hlin
    have hgf := hcomp_fd.comp_hasDerivAt (y i) hupd
    have hs : (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm (Pi.single i 1) =
        EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [EuclideanSpace.single]
    have hres := hgf.deriv.symm
    change fderiv ℝ f (e.symm y) (EuclideanSpace.single i 1) =
      deriv (fun s : ℝ => g (Function.update y i s)) (y i)
    simpa [g, e, ContinuousLinearMap.comp_apply, hs, Function.comp_def] using hres
  rw [← hset]
  have hpre : ∫ x in e ⁻¹' cube, fderiv ℝ f x (EuclideanSpace.single i 1) =
      ∫ x in e ⁻¹' cube, fderiv ℝ f (e.symm (e x)) (EuclideanSpace.single i 1) := by
    refine setIntegral_congr_fun (e.measurableSet_preimage.2 (MeasurableSet.univ_pi fun _ => measurableSet_Icc))
      fun x _ => by simp
  rw [hpre, hmp.setIntegral_preimage_emb e.measurableEmbedding (fun y => fderiv ℝ f (e.symm y) (EuclideanSpace.single i 1)) cube]
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) (fun y hy => hderiv y hy)]
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hsmp : MeasurePreserving split volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let box : Set (ℝ × (Fin 2 → ℝ)) := Icc (-R) R ×ˢ (Set.univ.pi fun _ : Fin 2 => Icc (-R) R)
  have hbox_eq : split ⁻¹' box = cube := by
    ext y; constructor
    · intro hy j _
      by_cases hj : j = i
      · subst hj; exact hy.1
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; exact hy.2 k (mem_univ k)
    · intro hy
      exact ⟨hy i (mem_univ i), fun k _ => hy (i.succAbove k) (mem_univ _)⟩
  have hpull : ∫ y in cube, deriv (fun s : ℝ => g (Function.update y i s)) (y i) =
      ∫ p in box, deriv (fun s : ℝ => g (split.symm (s, p.2))) p.1 := by
    have hms : MeasurableSet (split ⁻¹' box) := by
      rw [hbox_eq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
    rw [← hbox_eq, ← hsmp.setIntegral_preimage_emb split.measurableEmbedding
      (fun p => deriv (fun s : ℝ => g (split.symm (s, p.2))) p.1) box]
    refine setIntegral_congr_fun hms fun y _ => ?_
    congr 1; ext s; congr 1; ext j
    change Function.update y i s j = Fin.insertNth i s (Fin.removeNth i y) j
    by_cases hj : j = i
    · subst hj; simp [Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [Function.update_of_ne (Fin.succAbove_ne i k), Fin.insertNth_apply_succAbove]
      rfl
  rw [hpull]
  have hcont_p : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      deriv (fun s : ℝ => g (split.symm (s, p.2))) p.1) box := by
    have heq : EqOn (fun p : ℝ × (Fin 2 → ℝ) => deriv (fun s : ℝ => g (split.symm (s, p.2))) p.1)
        (fun p => fderiv ℝ f (e.symm (split.symm p)) (EuclideanSpace.single i 1)) box := by
      intro p hp
      have hy : split.symm p ∈ cube := by rw [← hbox_eq]; simpa [Set.mem_preimage] using hp
      have hupd : deriv (fun s : ℝ => g (split.symm (s, p.2))) p.1 =
          deriv (fun s : ℝ => g (Function.update (split.symm p) i s)) ((split.symm p) i) := by
        have hpi : (split.symm p) i = p.1 :=
          Fin.insertNth_apply_same (α := fun _ => ℝ) i p.1 p.2
        rw [hpi]; congr 1; ext s; congr 1; ext j
        change Fin.insertNth (α := fun _ => ℝ) i s p.2 j =
          Function.update (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2) i s j
        by_cases hj : j = i
        · subst hj; simp [Fin.insertNth_apply_same]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [Function.update_of_ne (Fin.succAbove_ne i k),
            Fin.insertNth_apply_succAbove (α := fun _ => ℝ),
            Fin.insertNth_apply_succAbove (α := fun _ => ℝ)]
      exact hupd.trans (hderiv _ hy).symm
    have hsplit_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) => split.symm p) := by
      refine continuous_pi fun j => ?_
      change Continuous (fun p : ℝ × (Fin 2 → ℝ) => Fin.insertNth (α := fun _ => ℝ) i p.1 p.2 j)
      by_cases hj : j = i
      · subst hj; simpa [Fin.insertNth_apply_same] using continuous_fst
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        have hfun : (fun p : ℝ × (Fin 2 → ℝ) =>
            Fin.insertNth (α := fun _ => ℝ) i p.1 p.2 (i.succAbove k)) =
            fun p => p.2 k := by
          ext p; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i p.1 p.2 k
        rw [hfun]; exact (continuous_apply k).comp continuous_snd
    refine ContinuousOn.congr (fun p hp => ?_) heq
    have hy : split.symm p ∈ cube := by rw [← hbox_eq]; simpa [Set.mem_preimage] using hp
    have he_cont : ContinuousAt (fun q : ℝ × (Fin 2 → ℝ) => e.symm (split.symm q)) p :=
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous.comp
        hsplit_cont).continuousAt
    exact (ContinuousAt.comp (g := fun y => fderiv ℝ f y (EuclideanSpace.single i 1))
      (f := fun q : ℝ × (Fin 2 → ℝ) => e.symm (split.symm q))
      (hU _ (hbox_mem hy)).2 he_cont).continuousWithinAt
  have hint_prod := hcont_p.integrableOn_compact
    (μ := (volume : Measure (ℝ × (Fin 2 → ℝ))))
    (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  change ∫ p in Icc (-R) R ×ˢ (Set.univ.pi fun _ : Fin 2 => Icc (-R) R),
    deriv (fun s => g (split.symm (s, p.2))) p.1 ∂(volume.prod volume) = 0
  have hint_prod' : Integrable (fun p : ℝ × (Fin 2 → ℝ) => deriv (fun s => g (split.symm (s, p.2))) p.1)
      ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Set.univ.pi fun _ : Fin 2 => Icc (-R) R))) := by
    rwa [Measure.prod_restrict]
  rw [← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint_prod']
  have hzero : ∀ z ∈ (Set.univ.pi fun _ : Fin 2 => Icc (-R) R),
      ∫ s in Icc (-R) R, deriv (fun r : ℝ => g (split.symm (r, z))) s = 0 := by
    intro z hz
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hmem (r : ℝ) (hr : r ∈ Icc (-R) R) : split.symm (r, z) ∈ cube := by
      rw [← hbox_eq]
      change split (split.symm (r, z)) ∈ box
      rw [split.apply_symm_apply]
      exact ⟨hr, hz⟩
    have hd : ∀ r ∈ uIcc (-R) R,
        HasDerivAt (fun r : ℝ => g (split.symm (r, z)))
          (deriv (fun s : ℝ => g (split.symm (s, z))) r) r := by
      intro r hr
      rw [uIcc_of_le (by linarith)] at hr
      have hlin : HasDerivAt (fun s : ℝ => split.symm (s, z)) (Pi.single i 1) r := by
        have heq_l : (fun s : ℝ => split.symm (s, z)) =
            fun s : ℝ => split.symm (r, z) + (s - r) • Pi.single i (1 : ℝ) := by
          ext s j
          by_cases hj : j = i
          · subst hj
            change Fin.insertNth (α := fun _ => ℝ) j s z j =
              Fin.insertNth (α := fun _ => ℝ) j r z j + (s - r) * (Pi.single (M := fun _ => ℝ) j (1 : ℝ) j)
            simp [Fin.insertNth_apply_same]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            change Fin.insertNth (α := fun _ => ℝ) i s z (i.succAbove k) =
              Fin.insertNth (α := fun _ => ℝ) i r z (i.succAbove k) +
                (s - r) * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) (i.succAbove k))
            rw [Fin.insertNth_apply_succAbove (α := fun _ => ℝ),
              Fin.insertNth_apply_succAbove (α := fun _ => ℝ),
              Pi.single_eq_of_ne (Fin.succAbove_ne i k), mul_zero, add_zero]
        rw [heq_l]
        simpa using (((hasDerivAt_id r).sub_const r).smul_const
          (Pi.single i (1 : ℝ) : Fin 3 → ℝ)).const_add (split.symm (r, z))
      have hlin2 := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt
        (x := split.symm (r, z))
      have hd1 : HasDerivAt (fun s : ℝ => g (split.symm (s, z))) _ r :=
        (hU _ (hbox_mem (hmem r hr))).1.hasFDerivAt.comp_hasDerivAt r (hlin2.comp_hasDerivAt r hlin)
      rwa [hd1.deriv]
    have hc : ContinuousOn (fun r : ℝ => deriv (fun s : ℝ => g (split.symm (s, z))) r) (uIcc (-R) R) := by
      rw [uIcc_of_le (by linarith)]
      have hpair : ContinuousOn (fun r : ℝ => (r, z)) (Icc (-R) R) :=
        continuousOn_id.prodMk (continuousOn_const (c := z))
      have hmaps : MapsTo (fun r : ℝ => (r, z)) (Icc (-R) R) box :=
        fun r hr => ⟨hr, hz⟩
      exact ContinuousOn.congr (hcont_p.comp hpair hmaps) fun _ _ => rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    have hsi (s : ℝ) : (e.symm (split.symm (s, z))) i = s := by
      change Fin.insertNth (α := fun _ => ℝ) i s z i = s
      exact Fin.insertNth_apply_same (α := fun _ => ℝ) i s z
    have hp1 : g (split.symm (R, z)) = 0 :=
      hsupp _ (hbox_mem (hmem R ⟨by linarith, le_rfl⟩)) ⟨i, by rw [hsi, abs_of_pos hR]⟩
    have hm1 : g (split.symm (-R, z)) = 0 :=
      hsupp _ (hbox_mem (hmem (-R) ⟨le_rfl, by linarith⟩)) ⟨i, by rw [hsi, abs_neg, abs_of_pos hR]⟩
    rw [hp1, hm1, sub_self]
  exact setIntegral_eq_zero_of_forall_eq_zero hzero

private theorem gronwall_zero_of_deriv_le {t₀ T K tstar : ℝ} {E E' : ℝ → ℝ}
    (ht₀T : t₀ ≤ T) (htstar : tstar ∈ Icc t₀ T)
    (hE_zero : E t₀ = 0)
    (hE_nonneg : ∀ t ∈ Icc t₀ T, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Icc t₀ T, HasDerivAt E (E' t) t)
    (hE_le : ∀ t ∈ Icc t₀ T, E' t ≤ K * E t) :
    E tstar = 0 := by
  let G (t : ℝ) : ℝ := Real.exp (-K * t) * E t
  have hG_deriv (t : ℝ) (ht : t ∈ Icc t₀ T) :
      HasDerivAt G (Real.exp (-K * t) * (E' t - K * E t)) t := by
    have he : HasDerivAt (fun s => Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -K * s) (-K) t := by
        simpa using (hasDerivAt_id t).const_mul (-K)
      exact (Real.hasDerivAt_exp _).comp t hlin
    have hm := he.mul (hE_deriv t ht)
    convert hm using 1; ring
  have hG_anti : AntitoneOn G (Icc t₀ T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ T)
      (fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hG_deriv t (interior_subset ht)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.2 (hE_le t (interior_subset ht))))
  have hle : G tstar ≤ G t₀ := hG_anti ⟨le_rfl, ht₀T⟩ htstar htstar.1
  have h0 : G t₀ = 0 := by simp [G, hE_zero]
  rw [h0] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hE_nonneg tstar htstar)

private theorem pointwise_zero_of_box_integral_zero {R : ℝ} {f : Vec3 → ℝ} {xstar : Vec3}
    (hbox_cpt : IsCompact {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R})
    (hf_cont : ContinuousOn f {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R})
    (hf_nn : ∀ x ∈ {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R}, 0 ≤ f x)
    (hf_int : ∫ x in {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R}, f x = 0)
    (hxstar_int : ∀ j : Fin 3, xstar j ∈ Ioo (-R) R) :
    f xstar = 0 := by
  let box3 : Set Vec3 := {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R}
  have hxstar_mem : xstar ∈ box3 := fun j => ⟨(hxstar_int j).1.le, (hxstar_int j).2.le⟩
  by_contra hnz
  have hpos : 0 < f xstar := lt_of_le_of_ne (hf_nn xstar hxstar_mem) (Ne.symm hnz)
  have hopen_int : IsOpen {x : Vec3 | ∀ j : Fin 3, x j ∈ Ioo (-R) R} := by
    have heq : {x : Vec3 | ∀ j : Fin 3, x j ∈ Ioo (-R) R} =
        ⋂ j : Fin 3, (fun x : Vec3 => x j) ⁻¹' Ioo (-R) R := by ext; simp
    rw [heq]; exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous
  have hf_at : ContinuousAt f xstar :=
    hf_cont.continuousAt (Filter.mem_of_superset (hopen_int.mem_nhds hxstar_int) fun x hx j =>
      ⟨(hx j).1.le, (hx j).2.le⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hopen_int.mem_nhds hxstar_int) (hf_at.eventually (Ioi_mem_nhds (half_lt_self hpos))))
  have hsub : Metric.ball xstar δ ⊆ box3 := fun x hx j => ⟨((hball hx).1 j).1.le, ((hball hx).1 j).2.le⟩
  have hball_fin : volume (Metric.ball xstar δ) < ⊤ := lt_of_le_of_lt (measure_mono hsub) hbox_cpt.measure_lt_top
  have h1 : ∫ _ in Metric.ball xstar δ, (f xstar / 2) ≤ ∫ x in Metric.ball xstar δ, f x :=
    setIntegral_mono_on (integrableOn_const (hs := hball_fin.ne))
      ((hf_cont.integrableOn_compact hbox_cpt).mono_set hsub)
      Metric.isOpen_ball.measurableSet fun x hx => (hball hx).2.le
  have h2 : ∫ x in Metric.ball xstar δ, f x ≤ ∫ x in box3, f x :=
    setIntegral_mono_set (hf_cont.integrableOn_compact hbox_cpt)
      (ae_restrict_of_forall_mem hbox_cpt.isClosed.measurableSet hf_nn)
      (Eventually.of_forall hsub)
  have h12 := h1.trans h2
  rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm, hf_int] at h12
  have hvol_pos : 0 < (volume (Metric.ball xstar δ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume xstar hδ).ne' hball_fin.ne
  linarith [mul_pos (half_pos hpos) hvol_pos]

private theorem vec_zero_of_energy_zero {m : ℕ} {cmin χv : ℝ} {Psum : ℝ}
    {w : EuclideanSpace ℝ (Fin m)} {dw : Fin m → Fin 4 → ℝ}
    (hcmin : 0 < cmin) (hχ : χv = 1)
    (hlow : cmin * χv * ∑ k : Fin m, ((w k) ^ 2 + ∑ a : Fin 4, (dw k a) ^ 2) ≤ Psum)
    (hP0 : Psum = 0) :
    w = 0 := by
  have hq_nn : 0 ≤ ∑ k : Fin m, ((w k) ^ 2 + ∑ a : Fin 4, (dw k a) ^ 2) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : cmin * ∑ k : Fin m, ((w k) ^ 2 + ∑ a : Fin 4, (dw k a) ^ 2) ≤ 0 := by
    rw [hχ, mul_one] at hlow; linarith
  have hq0 : ∑ k : Fin m, ((w k) ^ 2 + ∑ a : Fin 4, (dw k a) ^ 2) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h1 hcmin) hq_nn
  ext k
  have hk := le_antisymm
    ((Finset.single_le_sum (fun l _ => add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Finset.mem_univ k)).trans_eq hq0)
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsum_nn : 0 ≤ ∑ a : Fin 4, (dw k a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))

/-- **Unified finite-speed-of-propagation uniqueness on spacelike sublevel sets.**
If `w : Vec4 → EuclideanSpace ℝ (Fin m)` is `C²` on an open neighborhood `U` of
the compact box `[t₀, T] × [-R, R]³`, satisfies
`|∑ a b, A y a b * ∂_a ∂_b w_k y| ≤ M * ∑ l, (|w_l y| + ∑ a, |∂_a w_l y|)`,
vanishes with zero time derivative on `{t₀} × {φ ≤ 0}`, `φ > 0` on the lateral
boundary `[t₀, T] × ∂[-R, R]³`, and `{φ = 0}` is strictly spacelike for `A`
(`∂_0 φ > 0`, `A(dφ, dφ) < 0`), then `w = 0` on `{pack4 t x | t ∈ [t₀, T], φ < 0}`. -/
theorem wave_zero_on_sublevel {m : ℕ}
    {U : Set Vec4} (oU : IsOpen U)
    {t₀ T R : ℝ} (ht₀T : t₀ ≤ T) (hR : 0 < R)
    {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {φ : Vec4 → ℝ}
    {w : Vec4 → EuclideanSpace ℝ (Fin m)}
    {M : ℝ} (hM : 0 ≤ M)
    (hbig_sub : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → pack4 t x ∈ U)
    (hlat_pos : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      (∃ j : Fin 3, |x j| = R) → 0 < φ (pack4 t x))
    (hA_sm : ∀ a b, ContDiffOn ℝ 1 (fun y => A y a b) U)
    (hA_sym : ∀ y ∈ U, (A y).IsSymm)
    (hA_time : ∀ y ∈ U, A y 0 0 < 0)
    (hA_space : ∀ y ∈ U, ∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3, A y i.succ j.succ * v i * v j)
    (hφ_sm : ContDiffOn ℝ 1 φ U)
    (hφ_d0 : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (pack4 t x) = 0 → 0 < partialDeriv φ 0 (pack4 t x))
    (hφ_neg : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (pack4 t x) = 0 →
      matQuad (A (pack4 t x)) (fun a => partialDeriv φ a (pack4 t x))
        (fun a => partialDeriv φ a (pack4 t x)) < 0)
    (hw_sm : ContDiffOn ℝ 2 w U)
    (hwave : ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (pack4 t x) ≤ 0 → ∀ k : Fin m,
      |∑ a : Fin 4, ∑ b : Fin 4, A (pack4 t x) a b *
          partialDeriv (partialDeriv (fun y => w y k) b) a (pack4 t x)| ≤
        M * ∑ l : Fin m, (|w (pack4 t x) l| +
          ∑ a : Fin 4, |partialDeriv (fun y => w y l) a (pack4 t x)|))
    (hinit : ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → φ (pack4 t₀ x) ≤ 0 →
      w (pack4 t₀ x) = 0 ∧ ∀ k : Fin m, partialDeriv (fun y => w y k) 0 (pack4 t₀ x) = 0) :
    ∀ t ∈ Icc t₀ T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) →
      φ (pack4 t x) < 0 → w (pack4 t x) = 0 := by
  let box3 : Set Vec3 := {x : Vec3 | ∀ j : Fin 3, x j ∈ Icc (-R) R}
  let big : Set Vec4 := (fun p : ℝ × Vec3 => pack4 p.1 p.2) '' (Icc t₀ T ×ˢ box3)
  have hbox3_cpt : IsCompact box3 := by
    have heq : box3 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ''
        (Set.univ.pi fun _ : Fin 3 => Icc (-R) R) := by
      ext x; constructor
      · intro hx; exact ⟨x.ofLp, fun j _ => hx j, rfl⟩
      · rintro ⟨v, hv, rfl⟩ j; exact hv j (mem_univ j)
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous
  have hbig_cpt : IsCompact big := (isCompact_Icc.prod hbox3_cpt).image pack4_contDiff.continuous
  have hbigU : big ⊆ U := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact hbig_sub t ht x hx
  -- Step 1: Uniform coercivity of `A` on `big`, and derivative bound on `A`.
  obtain ⟨c₀, hc₀_pos, hcoerc⟩ := exists_uniform_coercivity hbig_cpt
    (fun a b => (hA_sm a b).continuousOn.mono hbigU)
    (fun y hy => hA_time y (hbigU hy))
    (fun y hy => hA_space y (hbigU hy))
  have hdA_cont (a b c : Fin 4) : ContinuousOn (partialDeriv (fun y => A y b c) a) big :=
    ((partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hA_sm b c) a).continuousOn).mono hbigU
  obtain ⟨CA, hCA_nonneg, hCA⟩ : ∃ CA : ℝ, 0 ≤ CA ∧ ∀ y ∈ big, ∀ a b c : Fin 4,
      |partialDeriv (fun z => A z b c) a y| ≤ CA := by
    by_cases hne : big.Nonempty
    · have hbd (a b c : Fin 4) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ big,
          |partialDeriv (fun z => A z b c) a y| ≤ B := by
        obtain ⟨y₀, _, hmax⟩ := hbig_cpt.exists_isMaxOn hne (hdA_cont a b c).abs
        exact ⟨max 0 |partialDeriv (fun z => A z b c) a y₀|, le_max_left _ _,
          fun y hy => (hmax hy).trans (le_max_right _ _)⟩
      choose B hB0 hB using hbd
      let S : Finset (Fin 4 × Fin 4 × Fin 4) := Finset.univ
      exact ⟨∑ p ∈ S, B p.1 p.2.1 p.2.2,
        Finset.sum_nonneg fun p _ => hB0 p.1 p.2.1 p.2.2,
        fun y hy a b c => (hB a b c y hy).trans
          (Finset.single_le_sum (fun p _ => hB0 p.1 p.2.1 p.2.2) (Finset.mem_univ (a, b, c)))⟩
    · exact ⟨0, le_rfl, fun y hy => (hne ⟨y, hy⟩).elim⟩
  -- Step 2: Strip width `lam₀ > 0` where `{φ ∈ [-lam₀, 0]}` is strictly spacelike on `big`.
  let dφ (y : Vec4) : Fin 4 → ℝ := fun a => partialDeriv φ a y
  have hdφ_cont (a : Fin 4) : ContinuousOn (fun y => dφ y a) big :=
    ((partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hφ_sm) a).continuousOn).mono hbigU
  have hQ_cont : ContinuousOn (fun y => matQuad (A y) (dφ y) (dφ y)) big :=
    continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
      (((hA_sm a b).continuousOn.mono hbigU).mul (hdφ_cont a)).mul (hdφ_cont b)
  let bad : Set Vec4 := big ∩ {y | φ y ≤ 0 ∧ ¬ (0 < dφ y 0 ∧ matQuad (A y) (dφ y) (dφ y) < 0)}
  have hbad_cl : IsClosed bad := by
    refine IsSeqClosed.isClosed fun seq y hseq hy => ?_
    have hy_big : y ∈ big := hbig_cpt.isClosed.mem_of_tendsto hy (Eventually.of_forall fun n => (hseq n).1)
    have hφ_le : φ y ≤ 0 :=
      le_of_tendsto (((hφ_sm.continuousOn.continuousAt (oU.mem_nhds (hbigU hy_big))).tendsto).comp hy)
        (Eventually.of_forall fun n => (hseq n).2.1)
    refine ⟨hy_big, hφ_le, ?_⟩
    rintro ⟨hd0, hqn⟩
    have hbad_open : IsOpen (Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ)) := isOpen_Ioi.prod isOpen_Iio
    have hpair : Tendsto (fun n => (dφ (seq n) 0, matQuad (A (seq n)) (dφ (seq n)) (dφ (seq n))))
        atTop (𝓝 (dφ y 0, matQuad (A y) (dφ y) (dφ y))) := by
      have hc1 : ContinuousAt (fun z => dφ z 0) y :=
        (partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hφ_sm) 0).continuousOn.continuousAt
          (oU.mem_nhds (hbigU hy_big))
      have hc2 : ContinuousAt (fun z => matQuad (A z) (dφ z) (dφ z)) y := by
        refine (ContinuousOn.continuousAt ?_ (oU.mem_nhds (hbigU hy_big)))
        exact continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
          (((hA_sm a b).continuousOn).mul
            (partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hφ_sm) a).continuousOn).mul
            (partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hφ_sm) b).continuousOn
      exact (hc1.tendsto.comp hy).prodMk_nhds (hc2.tendsto.comp hy)
    obtain ⟨n, hn⟩ := (hpair.eventually (hbad_open.mem_nhds ⟨hd0, hqn⟩)).exists
    exact (hseq n).2.2 hn
  obtain ⟨lam₀, hlam₀_pos, hstrip⟩ : ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ y ∈ big, φ y ∈ Icc (-lam₀) 0 →
      0 < dφ y 0 ∧ matQuad (A y) (dφ y) (dφ y) < 0 := by
    by_cases hbne : bad.Nonempty
    · obtain ⟨y₀, hy₀, hmax⟩ := (hbig_cpt.of_isClosed_subset hbad_cl inter_subset_left).exists_isMaxOn
        hbne (hφ_sm.continuousOn.mono (inter_subset_left.trans hbigU))
      have hneg : φ y₀ < 0 := by
        refine lt_of_le_of_ne hy₀.2.1 fun h0 => ?_
        obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, htx⟩ := hy₀.1
        rw [← htx] at h0
        exact hy₀.2.2 (by rw [← htx]; exact ⟨hφ_d0 t ht x hx h0, hφ_neg t ht x hx h0⟩)
      refine ⟨-φ y₀ / 2, by linarith, fun y hy hφy => ?_⟩
      by_contra hnot
      have hle : φ y ≤ φ y₀ := hmax ⟨hy, hφy.2, hnot⟩
      linarith [hφy.1]
    · refine ⟨1, one_pos, fun y hy hφy => ?_⟩
      by_contra hnot
      exact hbne ⟨y, hy, hφy.2, hnot⟩
  -- Step 3: Prove `w (pack4 t₀' x₀') = 0` for any target point with `φ < 0`.
  intro tstar htstar xstar hxstar hφstar
  let lam : ℝ := min lam₀ (-φ (pack4 tstar xstar))
  have hlam_pos : 0 < lam := lt_min hlam₀_pos (neg_pos.2 hφstar)
  let χ : Vec4 → ℝ := fun y => Real.smoothTransition (-φ y / lam)
  have hχ_sm : ContDiffOn ℝ 1 χ U :=
    (Real.smoothTransition.contDiff (n := 1)).comp_contDiffOn
      ((hφ_sm.neg).div_const lam)
  have hχ_nonneg (y : Vec4) : 0 ≤ χ y := Real.smoothTransition.nonneg _
  have hχ_zero {y : Vec4} (hy : 0 ≤ φ y) : χ y = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hy) hlam_pos.le)
  have hχ_one {y : Vec4} (hy : φ y ≤ -lam) : χ y = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hlam_pos).2 (by linarith))
  have hdχ_eq {y : Vec4} (hy : y ∈ U) (a : Fin 4) :
      partialDeriv χ a y =
        -(deriv (Real.smoothTransition : ℝ → ℝ) (-φ y / lam) / lam) * dφ y a := by
    have h1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (-φ y / lam)).hasDerivAt
    have h2 : HasFDerivAt (fun z => -φ z / lam) (-(1 / lam) • fderiv ℝ φ y) y := by
      have hf := (hφ_sm.contDiffAt (oU.mem_nhds hy)).differentiableAt one_ne_zero |>.hasFDerivAt
      have hmul := (hf.neg.mul_const (lam⁻¹))
      simpa [div_eq_mul_inv, smul_neg, neg_smul, mul_comm, one_div] using hmul
    have hcomp := (h1.comp_hasFDerivAt y h2).fderiv
    change fderiv ℝ (Real.smoothTransition ∘ fun z => -φ z / lam) y (EuclideanSpace.single a 1) = _
    rw [hcomp]
    simp only [smul_apply, dφ, partialDeriv, smul_eq_mul]
    ring
  -- Smooth component helper functions.
  let wk (k : Fin m) (y : Vec4) : ℝ := w y k
  let dw (k : Fin m) (y : Vec4) : Fin 4 → ℝ := fun a => partialDeriv (wk k) a y
  have hwk_sm (k : Fin m) : ContDiffOn ℝ 2 (wk k) U :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_sm
  have hdw_sm (k : Fin m) (a : Fin 4) : ContDiffOn ℝ 1 (fun y => dw k y a) U :=
    partialDeriv_contDiffOn oU (show ContDiffOn ℝ (1 + 1) _ U by norm_num; exact hwk_sm k) a
  -- Energy current `P k a y`.
  let fluxComp (k : Fin m) (a : Fin 4) (y : Vec4) : ℝ :=
    -(∑ b : Fin 4, A y a b * dw k y b * dw k y 0) +
      if a = 0 then (1 / 2 : ℝ) * matQuad (A y) (dw k y) (dw k y) + (1 / 2 : ℝ) * (wk k y) ^ 2 else 0
  let P (k : Fin m) (a : Fin 4) (y : Vec4) : ℝ := χ y * fluxComp k a y
  have hflux_sm (k : Fin m) (a : Fin 4) : ContDiffOn ℝ 1 (fluxComp k a) U := by
    have h1 : ContDiffOn ℝ 1 (fun y => -(∑ b : Fin 4, A y a b * dw k y b * dw k y 0)) U :=
      (ContDiffOn.sum fun b _ => ((hA_sm a b).mul (hdw_sm k b)).mul (hdw_sm k 0)).neg
    by_cases ha : a = 0
    · subst ha
      simp only [fluxComp, ↓reduceIte]
      have h2 : ContDiffOn ℝ 1 (fun y => (1 / 2 : ℝ) * matQuad (A y) (dw k y) (dw k y) +
          (1 / 2 : ℝ) * (wk k y) ^ 2) U :=
        (contDiffOn_const.mul (ContDiffOn.sum fun c _ => ContDiffOn.sum fun b _ =>
          ((hA_sm c b).mul (hdw_sm k c)).mul (hdw_sm k b))).add
          (contDiffOn_const.mul (((hwk_sm k).of_le (by norm_num)).pow 2))
      exact h1.add h2
    · simpa [fluxComp, ha] using h1
  have hP_sm (k : Fin m) (a : Fin 4) : ContDiffOn ℝ 1 (P k a) U := hχ_sm.mul (hflux_sm k a)
  -- Energy density positivity and pointwise divergence inequality on `big`.
  let qnorm (y : Vec4) : ℝ := ∑ k : Fin m, ((wk k y) ^ 2 + ∑ a : Fin 4, (dw k y a) ^ 2)
  let cmin : ℝ := min c₀ 1 / 2
  have hcmin_pos : 0 < cmin := by positivity
  have hP0_lower {y : Vec4} (hy : y ∈ big) :
      cmin * χ y * qnorm y ≤ ∑ k : Fin m, P k 0 y := by
    have hsingle (k : Fin m) : cmin * ((wk k y) ^ 2 + ∑ a : Fin 4, (dw k y a) ^ 2) ≤ fluxComp k 0 y := by
      have hid := energy_density_eq (hA_sym y (hbigU hy)) (dw k y)
      have hfeq : fluxComp k 0 y =
          ((1 / 2 : ℝ) * matQuad (A y) (dw k y) (dw k y) -
            dw k y 0 * ∑ b : Fin 4, A y 0 b * dw k y b) + (1 / 2 : ℝ) * (wk k y) ^ 2 := by
        have hswap : ∑ b : Fin 4, A y 0 b * dw k y b * dw k y 0 =
            dw k y 0 * ∑ b : Fin 4, A y 0 b * dw k y b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        simp only [fluxComp, ↓reduceIte, hswap]; ring
      rw [hfeq, hid]
      have hc := hcoerc y hy (dw k y)
      have h1 : cmin ≤ c₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2 : cmin ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      nlinarith [sq_nonneg (wk k y), Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg (dw k y a)]
    calc cmin * χ y * qnorm y
        = ∑ k : Fin m, χ y * (cmin * ((wk k y) ^ 2 + ∑ a : Fin 4, (dw k y a) ^ 2)) := by
          simp only [qnorm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : Fin m, χ y * fluxComp k 0 y :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsingle k) (hχ_nonneg y)
  have hP0_nonneg {y : Vec4} (hy : y ∈ big) : 0 ≤ ∑ k : Fin m, P k 0 y :=
    le_trans (mul_nonneg (mul_nonneg hcmin_pos.le (hχ_nonneg y))
      (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (hP0_lower hy)
  -- Divergence bound: `∑_k ∑_a ∂_a P k a y ≤ K * ∑_k P k 0 y` on `big`.
  let C1 : ℝ := 16 * CA + (5 * m : ℝ) * M + 1
  let K : ℝ := C1 / cmin
  have hdiv_le {t : ℝ} (ht : t ∈ Icc t₀ T) {x : Vec3} (hx : x ∈ box3) :
      ∑ k : Fin m, ∑ a : Fin 4, partialDeriv (P k a) a (pack4 t x) ≤
        K * ∑ k : Fin m, P k 0 (pack4 t x) := by
    let y := pack4 t x
    have hybig : y ∈ big := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    have hyU : y ∈ U := hbigU hybig
    have hbdry (k : Fin m) : ∑ a : Fin 4, partialDeriv χ a y * fluxComp k a y ≤ 0 := by
      by_cases hφin : φ y ∈ Icc (-lam) 0
      · have hst := hstrip y hybig ⟨le_trans (neg_le_neg (min_le_left _ _)) hφin.1, hφin.2⟩
        have hpos_sp : ∀ v : Fin 3 → ℝ,
            0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, A y i.succ j.succ * v i * v j := fun v => by
          by_cases hv : v = 0
          · simp [hv]
          · exact (hA_space y hyU v hv).le
        have hq := boundary_flux_nonneg (hA_sym y hyU) hpos_sp hst.1 hst.2 (dw k y)
        have hsum : ∑ a : Fin 4, dφ y a * fluxComp k a y =
            ((1 / 2 : ℝ) * dφ y 0 * matQuad (A y) (dw k y) (dw k y) -
              dw k y 0 * matQuad (A y) (dφ y) (dw k y)) + (1 / 2 : ℝ) * dφ y 0 * (wk k y) ^ 2 := by
          simp only [fluxComp, matQuad, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
          have h1 : ∑ a : Fin 4, dφ y a * -(∑ b : Fin 4, A y a b * dw k y b * dw k y 0) =
              -(dw k y 0 * ∑ a : Fin 4, ∑ b : Fin 4, A y a b * dφ y a * dw k y b) := by
            calc ∑ a : Fin 4, dφ y a * -(∑ b : Fin 4, A y a b * dw k y b * dw k y 0)
                = ∑ a : Fin 4, -(dw k y 0 * ∑ b : Fin 4, A y a b * dφ y a * dw k y b) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [mul_neg, Finset.mul_sum, Finset.mul_sum]
                  exact congrArg Neg.neg (Finset.sum_congr rfl fun b _ => by ring)
              _ = -(dw k y 0 * ∑ a : Fin 4, ∑ b : Fin 4, A y a b * dφ y a * dw k y b) := by
                  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          rw [h1, Finset.mul_sum]
          have h2 : ∑ a : Fin 4, dw k y 0 * ∑ b : Fin 4, A y a b * dφ y a * dw k y b =
              ∑ a : Fin 4, ∑ b : Fin 4, dw k y 0 * A y a b * dφ y a * dw k y b :=
            Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          rw [h2]; ring_nf
        have hterm : 0 ≤ ∑ a : Fin 4, dφ y a * fluxComp k a y := by
          rw [hsum]; exact add_nonneg hq (mul_nonneg (by linarith [hst.1]) (sq_nonneg _))
        have hmono : 0 ≤ deriv (Real.smoothTransition : ℝ → ℝ) (-φ y / lam) :=
          Real.smoothTransition.monotone.deriv_nonneg
        have hfac : ∑ a : Fin 4, partialDeriv χ a y * fluxComp k a y =
            -(deriv (Real.smoothTransition : ℝ → ℝ) (-φ y / lam) / lam) *
              ∑ a : Fin 4, dφ y a * fluxComp k a y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [hdχ_eq hyU a]; ring
        rw [hfac]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (div_nonneg hmono hlam_pos.le)) hterm
      · -- Outside `[-lam, 0]`, `smoothTransition` is locally constant, so `dχ = 0`.
        have hd0 : deriv (Real.smoothTransition : ℝ → ℝ) (-φ y / lam) = 0 := by
          have hcase : -φ y / lam < 0 ∨ 1 < -φ y / lam := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hφin
            rcases hφin with hlt | hgt
            · right; exact (one_lt_div hlam_pos).2 (by linarith)
            · left; exact div_neg_of_neg_of_pos (by linarith) hlam_pos
          rcases hcase with hn | hp
          · exact (EventuallyEq.deriv_eq (Filter.mem_of_superset (Iio_mem_nhds hn) fun s hs =>
              Real.smoothTransition.zero_of_nonpos hs.le)).trans (deriv_const _ 0)
          · exact (EventuallyEq.deriv_eq (Filter.mem_of_superset (Ioi_mem_nhds hp) fun s hs =>
              Real.smoothTransition.one_of_one_le hs.le)).trans (deriv_const _ 1)
        refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
        rw [hdχ_eq hyU a, hd0]; simp
    have hbulk (k : Fin m) (hφle : φ y ≤ 0) :
        ∑ a : Fin 4, partialDeriv (fluxComp k a) a y =
          -(∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y) * dw k y 0 -
          (∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) a y * dw k y b) * dw k y 0 +
          (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) 0 y * dw k y a * dw k y b) +
          wk k y * dw k y 0 := by
      have hdA (a b c : Fin 4) : DifferentiableAt ℝ (fun z => A z b c) y :=
        ((hA_sm b c).contDiffAt (oU.mem_nhds hyU)).differentiableAt one_ne_zero
      have hdd (a b : Fin 4) : DifferentiableAt ℝ (fun z => dw k z b) y :=
        ((hdw_sm k b).contDiffAt (oU.mem_nhds hyU)).differentiableAt one_ne_zero
      have hdw_at : DifferentiableAt ℝ (wk k) y :=
        (((hwk_sm k).contDiffAt (oU.mem_nhds hyU)).of_le (by norm_num)).differentiableAt one_ne_zero
      have hpart1 (a : Fin 4) :
          partialDeriv (fun z => -(∑ b : Fin 4, A z a b * dw k z b * dw k z 0)) a y =
            -(∑ b : Fin 4, partialDeriv (fun z => A z a b) a y * dw k y b * dw k y 0 +
              ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y * dw k y 0 +
              ∑ b : Fin 4, A y a b * dw k y b * partialDeriv (partialDeriv (wk k) 0) a y) := by
        have hneg_d : fderiv ℝ (fun z => -(∑ b : Fin 4, A z a b * dw k z b * dw k z 0)) y =
            -fderiv ℝ (fun z => ∑ b : Fin 4, A z a b * dw k z b * dw k z 0) y :=
          fderiv_neg
        simp only [partialDeriv, hneg_d, neg_apply]
        have hsd := partialDeriv_finset_sum Finset.univ
          (f := fun b z => A z a b * dw k z b * dw k z 0)
          (fun b _ => ((hdA a a b).mul (hdd a b)).mul (hdd a 0)) a
        change -(partialDeriv (fun z => ∑ b : Fin 4, A z a b * dw k z b * dw k z 0) a y) = _
        rw [hsd]
        congr 1
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        have h1 : fderiv ℝ (fun z => A z a b * dw k z b * dw k z 0) y =
            (A y a b * dw k y b) • fderiv ℝ (fun z => dw k z 0) y +
              dw k y 0 • fderiv ℝ (fun z => A z a b * dw k z b) y :=
          fderiv_fun_mul ((hdA a a b).mul (hdd a b)) (hdd a 0)
        have h2 : fderiv ℝ (fun z => A z a b * dw k z b) y =
            A y a b • fderiv ℝ (fun z => dw k z b) y +
              dw k y b • fderiv ℝ (fun z => A z a b) y :=
          fderiv_fun_mul (hdA a a b) (hdd a b)
        simp only [partialDeriv]
        rw [h1, h2]
        simp only [add_apply, smul_apply, smul_eq_mul, dw]
        ring
      have hpart2 :
          partialDeriv (fun z => (1 / 2 : ℝ) * matQuad (A z) (dw k z) (dw k z) +
              (1 / 2 : ℝ) * (wk k z) ^ 2) 0 y =
            (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) 0 y * dw k y a * dw k y b) +
            (∑ a : Fin 4, ∑ b : Fin 4, A y a b * dw k y b * partialDeriv (partialDeriv (wk k) a) 0 y) +
            wk k y * dw k y 0 := by
        have hmq_d : DifferentiableAt ℝ (fun z => matQuad (A z) (dw k z) (dw k z)) y :=
          DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
            ((hdA 0 a b).mul (hdd 0 a)).mul (hdd 0 b)
        have hfd_add : fderiv ℝ (fun z => (1 / 2 : ℝ) * matQuad (A z) (dw k z) (dw k z) +
              (1 / 2 : ℝ) * (wk k z) ^ 2) y =
            fderiv ℝ (fun z => (1 / 2 : ℝ) * matQuad (A z) (dw k z) (dw k z)) y +
              fderiv ℝ (fun z => (1 / 2 : ℝ) * (wk k z) ^ 2) y :=
          fderiv_fun_add (hmq_d.const_mul (1 / 2 : ℝ)) ((hdw_at.pow 2).const_mul (1 / 2 : ℝ))
        have hfd_m1 := fderiv_const_mul hmq_d (1 / 2 : ℝ)
        have hfd_m2 : fderiv ℝ (fun z => (1 / 2 : ℝ) * (wk k z) ^ 2) y =
            (1 / 2 : ℝ) • fderiv ℝ (fun z => (wk k z) ^ 2) y :=
          fderiv_const_mul (hdw_at.pow 2) (1 / 2 : ℝ)
        have hlin : partialDeriv (fun z => (1 / 2 : ℝ) * matQuad (A z) (dw k z) (dw k z) +
            (1 / 2 : ℝ) * (wk k z) ^ 2) 0 y =
            (1 / 2 : ℝ) * partialDeriv (fun z => matQuad (A z) (dw k z) (dw k z)) 0 y +
            (1 / 2 : ℝ) * partialDeriv (fun z => (wk k z) ^ 2) 0 y := by
          unfold partialDeriv
          rw [hfd_add]
          simp only [add_apply, hfd_m1, hfd_m2, smul_apply, smul_eq_mul]
        rw [hlin]
        have hsq : partialDeriv (fun z => (wk k z) ^ 2) 0 y = 2 * wk k y * dw k y 0 := by
          have h := fderiv_fun_mul hdw_at hdw_at
          simp only [partialDeriv, pow_two, h, add_apply, smul_apply, smul_eq_mul, dw]
          ring
        have hmq : partialDeriv (fun z => matQuad (A z) (dw k z) (dw k z)) 0 y =
            (∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) 0 y * dw k y a * dw k y b) +
            2 * ∑ a : Fin 4, ∑ b : Fin 4, A y a b * dw k y b * partialDeriv (partialDeriv (wk k) a) 0 y := by
          rw [show (fun z => matQuad (A z) (dw k z) (dw k z)) =
              fun z => ∑ a : Fin 4, ∑ b : Fin 4, A z a b * dw k z a * dw k z b from rfl]
          rw [partialDeriv_finset_sum Finset.univ
            (f := fun a z => ∑ b : Fin 4, A z a b * dw k z a * dw k z b)
            (fun a _ => DifferentiableAt.fun_sum fun b _ =>
              ((hdA 0 a b).mul (hdd 0 a)).mul (hdd 0 b)) 0]
          have hinner (a : Fin 4) :
              partialDeriv (fun z => ∑ b : Fin 4, A z a b * dw k z a * dw k z b) 0 y =
                (∑ b : Fin 4, partialDeriv (fun z => A z a b) 0 y * dw k y a * dw k y b) +
                (∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) a) 0 y * dw k y b) +
                (∑ b : Fin 4, A y a b * dw k y a * partialDeriv (partialDeriv (wk k) b) 0 y) := by
            rw [partialDeriv_finset_sum Finset.univ (f := fun b z => A z a b * dw k z a * dw k z b)
                  (fun b _ => ((hdA 0 a b).mul (hdd 0 a)).mul (hdd 0 b)) 0,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            have h1 : fderiv ℝ (fun z => A z a b * dw k z a * dw k z b) y =
                (A y a b * dw k y a) • fderiv ℝ (fun z => dw k z b) y +
                  dw k y b • fderiv ℝ (fun z => A z a b * dw k z a) y :=
              fderiv_fun_mul ((hdA 0 a b).mul (hdd 0 a)) (hdd 0 b)
            have h2 : fderiv ℝ (fun z => A z a b * dw k z a) y =
                A y a b • fderiv ℝ (fun z => dw k z a) y +
                  dw k y a • fderiv ℝ (fun z => A z a b) y :=
              fderiv_fun_mul (hdA 0 a b) (hdd 0 a)
            simp only [partialDeriv]
            rw [h1, h2]
            simp only [add_apply, smul_apply, smul_eq_mul, dw]
            ring
          simp_rw [hinner, Finset.sum_add_distrib]
          have hsym_eq : ∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) a) 0 y * dw k y b =
              ∑ a : Fin 4, ∑ b : Fin 4, A y a b * dw k y a * partialDeriv (partialDeriv (wk k) b) 0 y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hs := congrFun (congrFun (hA_sym y hyU) a) b
            simp only [Matrix.transpose_apply] at hs
            rw [hs]; ring
          have hsym2 : ∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) a) 0 y * dw k y b =
              ∑ a : Fin 4, ∑ b : Fin 4, A y a b * dw k y b * partialDeriv (partialDeriv (wk k) a) 0 y := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          linarith
        rw [hmq, hsq]; ring
      have hcomm (a : Fin 4) :
          partialDeriv (partialDeriv (wk k) 0) a y = partialDeriv (partialDeriv (wk k) a) 0 y :=
        partialDeriv_comm ((hwk_sm k).contDiffAt (oU.mem_nhds hyU)) a 0
      have hcancel :
          ∑ a : Fin 4, ∑ b : Fin 4, A y a b * dw k y b * partialDeriv (partialDeriv (wk k) 0) a y =
          ∑ a : Fin 4, ∑ b : Fin 4, A y a b * dw k y b * partialDeriv (partialDeriv (wk k) a) 0 y :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [partialDeriv_comm ((hwk_sm k).contDiffAt (oU.mem_nhds hyU)) a 0]
      have hsplit : ∑ a : Fin 4, partialDeriv (fluxComp k a) a y =
          (∑ a : Fin 4, partialDeriv (fun z => -(∑ b : Fin 4, A z a b * dw k z b * dw k z 0)) a y) +
          partialDeriv (fun z => (1 / 2 : ℝ) * matQuad (A z) (dw k z) (dw k z) +
            (1 / 2 : ℝ) * (wk k z) ^ 2) 0 y := by
        have hsum_add : ∀ a : Fin 4, partialDeriv (fluxComp k a) a y =
            partialDeriv (fun z => -(∑ b : Fin 4, A z a b * dw k z b * dw k z 0)) a y +
            if a = 0 then partialDeriv (fun z => (1 / 2 : ℝ) * matQuad (A z) (dw k z) (dw k z) +
              (1 / 2 : ℝ) * (wk k z) ^ 2) 0 y else 0 := by
          intro a; by_cases ha : a = 0
          · subst ha
            simp only [fluxComp, ↓reduceIte]
            exact partialDeriv_add
              ((DifferentiableAt.fun_sum fun b _ => ((hdA 0 0 b).mul (hdd 0 b)).mul (hdd 0 0)).neg)
              (((differentiableAt_const _).mul (DifferentiableAt.fun_sum fun c _ =>
                DifferentiableAt.fun_sum fun b _ => ((hdA 0 c b).mul (hdd 0 c)).mul (hdd 0 b))).add
                ((differentiableAt_const _).mul (hdw_at.pow 2))) 0
          · simp [fluxComp, ha]
        simp only [hsum_add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsplit]
      simp_rw [hpart1, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rw [hpart2, hcancel]
      have hfactor1 : ∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y * dw k y 0 =
          (∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y) * dw k y 0 := by
        simp_rw [Finset.sum_mul]
      have hfactor2 : ∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) a y * dw k y b * dw k y 0 =
          (∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) a y * dw k y b) * dw k y 0 := by
        simp_rw [Finset.sum_mul]
      rw [hfactor1, hfactor2]; ring
    have hprod (k : Fin m) : ∑ a : Fin 4, partialDeriv (P k a) a y =
        (∑ a : Fin 4, partialDeriv χ a y * fluxComp k a y) +
        χ y * ∑ a : Fin 4, partialDeriv (fluxComp k a) a y := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ =>
        partialDeriv_mul ((hχ_sm.contDiffAt (oU.mem_nhds hyU)).differentiableAt one_ne_zero)
          ((hflux_sm k a).contDiffAt (oU.mem_nhds hyU) |>.differentiableAt one_ne_zero) a
    have hstep1 : ∑ k : Fin m, ∑ a : Fin 4, partialDeriv (P k a) a y ≤
        χ y * ∑ k : Fin m, ∑ a : Fin 4, partialDeriv (fluxComp k a) a y := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by rw [hprod k]; linarith [hbdry k]
    by_cases hφle : φ y ≤ 0
    · have hsum_bulk : ∑ k : Fin m, ∑ a : Fin 4, partialDeriv (fluxComp k a) a y ≤ C1 * qnorm y := by
        let S_all : ℝ := ∑ l : Fin m, (|wk l y| + ∑ a : Fin 4, |dw l y a|)
        have hS_sq : S_all ^ 2 ≤ (5 * m : ℝ) * qnorm y := by
          have h1 (l : Fin m) : (|wk l y| + ∑ a : Fin 4, |dw l y a|) ^ 2 ≤
              5 * ((wk l y) ^ 2 + ∑ a : Fin 4, (dw l y a) ^ 2) := by
            have hcard := sq_sum_le_card_mul_sum_sq_real (s := (Finset.univ : Finset (Fin 4)))
              (f := fun a => |dw l y a|)
            simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcard
            norm_num at hcard
            have h2 := sq_nonneg (2 * |wk l y| - (1 / 2 : ℝ) * ∑ a : Fin 4, |dw l y a|)
            nlinarith [sq_abs (wk l y)]
          have hm := sq_sum_le_card_mul_sum_sq_real (s := (Finset.univ : Finset (Fin m)))
            (f := fun l => |wk l y| + ∑ a : Fin 4, |dw l y a|)
          simp only [Finset.card_univ, Fintype.card_fin] at hm
          calc S_all ^ 2
              ≤ (m : ℝ) * ∑ l : Fin m, (|wk l y| + ∑ a : Fin 4, |dw l y a|) ^ 2 := hm
            _ ≤ (m : ℝ) * ∑ l : Fin m, 5 * ((wk l y) ^ 2 + ∑ a : Fin 4, (dw l y a) ^ 2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => h1 l) (Nat.cast_nonneg m)
            _ = (5 * m : ℝ) * qnorm y := by rw [← Finset.mul_sum]; ring
        have hsingle (k : Fin m) : ∑ a : Fin 4, partialDeriv (fluxComp k a) a y ≤
            (16 * CA + 1) * ((wk k y) ^ 2 + ∑ a : Fin 4, (dw k y a) ^ 2) + M * S_all * |dw k y 0| := by
          rw [hbulk k hφle]
          have hwv := hwave t ht x hx hφle k
          have ht1 : -(∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y) * dw k y 0 ≤
              M * S_all * |dw k y 0| := by
            calc _ ≤ |-(∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y) * dw k y 0| :=
                  le_abs_self _
              _ = |∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y| * |dw k y 0| := by
                  rw [abs_mul, abs_neg]
              _ ≤ _ := mul_le_mul_of_nonneg_right hwv (abs_nonneg _)
          have hpair (a b s : Fin 4) :
              |partialDeriv (fun z => A z a b) s y * dw k y b * dw k y 0| ≤
                CA * ((dw k y b) ^ 2 + (dw k y 0) ^ 2) / 2 := by
            have h1 := hCA y hybig s a b
            have hsq1 : |dw k y b| ^ 2 = (dw k y b) ^ 2 := sq_abs _
            have hsq2 : |dw k y 0| ^ 2 = (dw k y 0) ^ 2 := sq_abs _
            have hmul : |dw k y b| * |dw k y 0| ≤ ((dw k y b) ^ 2 + (dw k y 0) ^ 2) / 2 := by
              nlinarith [sq_nonneg (|dw k y b| - |dw k y 0|)]
            calc |partialDeriv (fun z => A z a b) s y * dw k y b * dw k y 0|
                = |partialDeriv (fun z => A z a b) s y| * (|dw k y b| * |dw k y 0|) := by
                  rw [abs_mul, abs_mul, mul_assoc]
              _ ≤ CA * (((dw k y b) ^ 2 + (dw k y 0) ^ 2) / 2) :=
                  mul_le_mul h1 hmul (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hCA_nonneg
              _ = CA * ((dw k y b) ^ 2 + (dw k y 0) ^ 2) / 2 := by ring
          have hpair2 (a b : Fin 4) :
              |partialDeriv (fun z => A z a b) 0 y * dw k y a * dw k y b| ≤
                CA * ((dw k y a) ^ 2 + (dw k y b) ^ 2) / 2 := by
            have h1 := hCA y hybig 0 a b
            have hsq1 : |dw k y a| ^ 2 = (dw k y a) ^ 2 := sq_abs _
            have hsq2 : |dw k y b| ^ 2 = (dw k y b) ^ 2 := sq_abs _
            have hmul : |dw k y a| * |dw k y b| ≤ ((dw k y a) ^ 2 + (dw k y b) ^ 2) / 2 := by
              nlinarith [sq_nonneg (|dw k y a| - |dw k y b|)]
            calc |partialDeriv (fun z => A z a b) 0 y * dw k y a * dw k y b|
                = |partialDeriv (fun z => A z a b) 0 y| * (|dw k y a| * |dw k y b|) := by
                  rw [abs_mul, abs_mul, mul_assoc]
              _ ≤ CA * (((dw k y a) ^ 2 + (dw k y b) ^ 2) / 2) :=
                  mul_le_mul h1 hmul (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hCA_nonneg
              _ = CA * ((dw k y a) ^ 2 + (dw k y b) ^ 2) / 2 := by ring
          have h0le : (dw k y 0) ^ 2 ≤ ∑ a : Fin 4, (dw k y a) ^ 2 :=
            Finset.single_le_sum (fun a _ => sq_nonneg _) (Finset.mem_univ 0)
          have hsn_d : 0 ≤ ∑ a : Fin 4, (dw k y a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have ht2 : -(∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) a y * dw k y b) * dw k y 0 ≤
              10 * CA * ∑ a : Fin 4, (dw k y a) ^ 2 := by
            have hsum_bd : ∑ a : Fin 4, ∑ b : Fin 4, CA * ((dw k y b) ^ 2 + (dw k y 0) ^ 2) / 2 =
                2 * CA * (∑ b : Fin 4, (dw k y b) ^ 2) + 8 * CA * (dw k y 0) ^ 2 := by
              have hinner (a : Fin 4) : ∑ b : Fin 4, CA * ((dw k y b) ^ 2 + (dw k y 0) ^ 2) / 2 =
                  (CA / 2) * (∑ b : Fin 4, (dw k y b) ^ 2) + 2 * CA * (dw k y 0) ^ 2 := by
                have hsplit : ∑ b : Fin 4, CA * ((dw k y b) ^ 2 + (dw k y 0) ^ 2) / 2 =
                    (CA / 2) * (∑ b : Fin 4, (dw k y b) ^ 2) + ∑ _ : Fin 4, (CA / 2) * (dw k y 0) ^ 2 := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun b _ => by ring
                rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
              rw [Finset.sum_congr rfl fun a _ => hinner a, Finset.sum_add_distrib,
                Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, nsmul_eq_mul]; ring
            calc _ ≤ |-(∑ a : Fin 4, (∑ b : Fin 4, partialDeriv (fun z => A z a b) a y * dw k y b) * dw k y 0)| := by
                  rw [neg_mul, Finset.sum_mul]; exact le_abs_self _
              _ = |∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) a y * dw k y b * dw k y 0| := by
                  rw [abs_neg]; simp_rw [Finset.sum_mul]
              _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, |partialDeriv (fun z => A z a b) a y * dw k y b * dw k y 0| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
              _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, CA * ((dw k y b) ^ 2 + (dw k y 0) ^ 2) / 2 :=
                  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b a
              _ = 2 * CA * (∑ b : Fin 4, (dw k y b) ^ 2) + 8 * CA * (dw k y 0) ^ 2 := hsum_bd
              _ ≤ 10 * CA * ∑ a : Fin 4, (dw k y a) ^ 2 := by
                  nlinarith [mul_le_mul_of_nonneg_left h0le hCA_nonneg]
          have ht3 : (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4,
              partialDeriv (fun z => A z a b) 0 y * dw k y a * dw k y b) ≤
              2 * CA * ∑ a : Fin 4, (dw k y a) ^ 2 := by
            have hsum_bd : ∑ a : Fin 4, ∑ b : Fin 4, CA * ((dw k y a) ^ 2 + (dw k y b) ^ 2) / 2 =
                4 * CA * ∑ a : Fin 4, (dw k y a) ^ 2 := by
              have hinner (a : Fin 4) : ∑ b : Fin 4, CA * ((dw k y a) ^ 2 + (dw k y b) ^ 2) / 2 =
                  2 * CA * (dw k y a) ^ 2 + (CA / 2) * ∑ b : Fin 4, (dw k y b) ^ 2 := by
                have hsplit : ∑ b : Fin 4, CA * ((dw k y a) ^ 2 + (dw k y b) ^ 2) / 2 =
                    (∑ _ : Fin 4, (CA / 2) * (dw k y a) ^ 2) + (CA / 2) * ∑ b : Fin 4, (dw k y b) ^ 2 := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun b _ => by ring
                rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
              simp_rw [hinner]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]; ring
            calc _ ≤ (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
                  |partialDeriv (fun z => A z a b) 0 y * dw k y a * dw k y b| :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => le_abs_self _) (by norm_num)
              _ ≤ (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, CA * ((dw k y a) ^ 2 + (dw k y b) ^ 2) / 2 :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair2 a b) (by norm_num)
              _ = 2 * CA * ∑ a : Fin 4, (dw k y a) ^ 2 := by rw [hsum_bd]; ring
          have ht4 : wk k y * dw k y 0 ≤ (wk k y) ^ 2 + (dw k y 0) ^ 2 := by
            nlinarith [sq_nonneg (wk k y - dw k y 0)]
          have ht1' : -(∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y) * dw k y 0 ≤
              M * S_all * |dw k y 0| := ht1
          have hgoal_eq : (-∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y) * dw k y 0 -
              (∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) a y * dw k y b) * dw k y 0 =
              (-(∑ a : Fin 4, ∑ b : Fin 4, A y a b * partialDeriv (partialDeriv (wk k) b) a y) * dw k y 0) +
              (-(∑ a : Fin 4, ∑ b : Fin 4, partialDeriv (fun z => A z a b) a y * dw k y b) * dw k y 0) := by ring
          rw [hgoal_eq]
          linarith [ht1', ht2, ht3, ht4, mul_nonneg hCA_nonneg hsn_d, mul_nonneg hCA_nonneg (sq_nonneg (wk k y)), h0le, sq_nonneg (wk k y)]
        have hsum_d0 : ∑ k : Fin m, |dw k y 0| ≤ S_all :=
          Finset.sum_le_sum fun k _ => by
            have h1 : |dw k y 0| ≤ ∑ a : Fin 4, |dw k y a| :=
              Finset.single_le_sum (f := fun a : Fin 4 => |dw k y a|) (fun a _ => abs_nonneg _) (Finset.mem_univ (0 : Fin 4))
            linarith [abs_nonneg (wk k y)]
        have hS_nn : 0 ≤ S_all := Finset.sum_nonneg fun k _ =>
          add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        calc ∑ k : Fin m, ∑ a : Fin 4, partialDeriv (fluxComp k a) a y
            ≤ ∑ k : Fin m, ((16 * CA + 1) * ((wk k y) ^ 2 + ∑ a : Fin 4, (dw k y a) ^ 2) +
                M * S_all * |dw k y 0|) := Finset.sum_le_sum fun k _ => hsingle k
          _ = (16 * CA + 1) * qnorm y + M * S_all * ∑ k : Fin m, |dw k y 0| := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (16 * CA + 1) * qnorm y + M * (S_all ^ 2) := by
              have := mul_le_mul_of_nonneg_left hsum_d0 (mul_nonneg hM hS_nn)
              linarith [pow_two S_all]
          _ ≤ (16 * CA + 1) * qnorm y + M * ((5 * m : ℝ) * qnorm y) := by
              linarith [mul_le_mul_of_nonneg_left hS_sq hM]
          _ = C1 * qnorm y := by simp only [C1]; ring
      calc ∑ k : Fin m, ∑ a : Fin 4, partialDeriv (P k a) a y
          ≤ χ y * (C1 * qnorm y) := hstep1.trans (mul_le_mul_of_nonneg_left hsum_bulk (hχ_nonneg y))
        _ = K * (cmin * χ y * qnorm y) := by simp only [K]; field_simp [hcmin_pos.ne']
        _ ≤ K * ∑ k : Fin m, P k 0 y := mul_le_mul_of_nonneg_left (hP0_lower hybig)
            (div_nonneg (by positivity) hcmin_pos.le)
    · have hχ0 : χ y = 0 := hχ_zero (le_of_not_ge hφle)
      have hP0z : ∑ k : Fin m, P k 0 y = 0 := Finset.sum_eq_zero fun k _ => by simp [P, hχ0]
      exact hstep1.trans_eq (by rw [hχ0, hP0z]; norm_num)
  -- Step 4: Integrate `E(t) = ∫_{box3} ∑_k P k 0 (pack4 t x)` and apply `e^{-Kt}` monotonicity.
  let E (t : ℝ) : ℝ := ∫ x in box3, ∑ k : Fin m, P k 0 (pack4 t x)
  have hE_nonneg (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 ≤ E t :=
    setIntegral_nonneg hbox3_cpt.isClosed.measurableSet fun x hx =>
      hP0_nonneg ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have hE_zero : E t₀ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => Finset.sum_eq_zero fun k _ => ?_
    by_cases hlt : φ (pack4 t₀ x) < 0
    · obtain ⟨h0, h0d⟩ := hinit x hx hlt.le
      have hwk0 : wk k (pack4 t₀ x) = 0 := congrFun (congrArg WithLp.ofLp h0) k
      have hdw0 : dw k (pack4 t₀ x) 0 = 0 := h0d k
      have hdw_sp (i : Fin 3) : dw k (pack4 t₀ x) i.succ = 0 := by
        have hopen : ∀ᶠ z in 𝓝 x, z ∈ box3 ∧ φ (pack4 t₀ z) < 0 := by
          have hc1 : ContinuousAt (fun z : Vec3 => φ (pack4 t₀ z)) x :=
            (hφ_sm.continuousOn.continuousAt (oU.mem_nhds (hbig_sub t₀ ⟨le_rfl, ht₀T⟩ x hx))).comp
              (pack4_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
          have hlat := hlat_pos t₀ ⟨le_rfl, ht₀T⟩ x hx
          have hxin : ∀ j : Fin 3, x j ∈ Ioo (-R) R := fun j =>
            ⟨lt_of_le_of_ne (hx j).1 fun heq => not_lt.2 hlt.le (hlat ⟨j, by rw [← heq, abs_neg, abs_of_pos hR]⟩),
             lt_of_le_of_ne (hx j).2 fun heq => not_lt.2 hlt.le (hlat ⟨j, by rw [heq, abs_of_pos hR]⟩)⟩
          have hbox_nhd : ∀ᶠ z in 𝓝 x, z ∈ box3 := by
            have hopenI : IsOpen {z : Vec3 | ∀ j : Fin 3, z j ∈ Ioo (-R) R} := by
              have heq : {z : Vec3 | ∀ j : Fin 3, z j ∈ Ioo (-R) R} =
                  ⋂ j : Fin 3, (fun z : Vec3 => z j) ⁻¹' Ioo (-R) R := by ext; simp
              rw [heq]; exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous
            exact Filter.mem_of_superset (hopenI.mem_nhds hxin) fun z hz j => ⟨(hz j).1.le, (hz j).2.le⟩
          exact Filter.inter_mem hbox_nhd (hc1.eventually (Iio_mem_nhds hlt))
        have hfeq : (fun z : Vec3 => wk k (pack4 t₀ z)) =ᶠ[𝓝 x] 0 :=
          hopen.mono fun z ⟨hzb, hzf⟩ => congrFun (congrArg WithLp.ofLp (hinit z hzb hzf.le).1) k
        have hdiff := ((hwk_sm k).contDiffAt (oU.mem_nhds (hbig_sub t₀ ⟨le_rfl, ht₀T⟩ x hx))).of_le
          (by norm_num) |>.differentiableAt one_ne_zero
        rw [show dw k (pack4 t₀ x) i.succ = partialDeriv (wk k) i.succ (pack4 t₀ x) from rfl,
            partialDeriv_space_eq_fderiv i hdiff, hfeq.fderiv_eq]
        simp
      have hdw_all : dw k (pack4 t₀ x) = 0 := by
        ext a; cases a using Fin.cases with
        | zero => exact hdw0
        | succ i => exact hdw_sp i
      simp [P, fluxComp, matQuad, hwk0, hdw_all]
    · simp [P, hχ_zero (le_of_not_gt hlt)]
  -- Differentiate `E` on `[t₀, T]` using dominated differentiation on compact `box3`.
  have hE_deriv (t : ℝ) (ht : t ∈ Icc t₀ T) :
      HasDerivAt E (∫ x in box3, ∑ k : Fin m, partialDeriv (P k 0) 0 (pack4 t x)) t := by
    have ht_open : ∀ᶠ s in 𝓝 t, ∀ x ∈ box3, pack4 s x ∈ U := by
      have htube : {t} ×ˢ box3 ⊆ (fun p : ℝ × Vec3 => pack4 p.1 p.2) ⁻¹' U := by
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        have hst : s = t := mem_singleton_iff.1 hs
        subst hst; exact hbig_sub s ht x hx
      obtain ⟨V₁, V₂, oV₁, _, htV₁, hbox_sub, hprod_sub⟩ :=
        generalized_tube_lemma isCompact_singleton hbox3_cpt (oU.preimage pack4_contDiff.continuous) htube
      exact Filter.mem_of_superset (oV₁.mem_nhds (htV₁ rfl)) fun s hs x hx =>
        hprod_sub (Set.mk_mem_prod hs (hbox_sub hx))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 ht_open
    have hK_cpt : IsCompact (Metric.closedBall t (δ / 2) ×ˢ box3) :=
      (isCompact_closedBall t (δ / 2)).prod hbox3_cpt
    have hK_U : ∀ p ∈ Metric.closedBall t (δ / 2) ×ˢ box3, pack4 p.1 p.2 ∈ U := fun p hp =>
      hδ_sub (Metric.closedBall_subset_ball (by linarith) hp.1) p.2 hp.2
    have hcont_f : ContinuousOn (fun p : ℝ × Vec3 => ∑ k : Fin m, P k 0 (pack4 p.1 p.2))
        (Metric.closedBall t (δ / 2) ×ˢ box3) :=
      (continuousOn_finsetSum _ fun k _ => (hP_sm k 0).continuousOn).comp
        pack4_contDiff.continuous.continuousOn hK_U
    have hcont_df : ContinuousOn (fun p : ℝ × Vec3 =>
        ∑ k : Fin m, partialDeriv (P k 0) 0 (pack4 p.1 p.2)) (Metric.closedBall t (δ / 2) ×ˢ box3) :=
      (continuousOn_finsetSum _ fun k _ =>
        (partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hP_sm k 0) 0).continuousOn).comp
        pack4_contDiff.continuous.continuousOn hK_U
    obtain ⟨p₀, _, hbound⟩ := hK_cpt.exists_isMaxOn ⟨(t, 0), Metric.mem_closedBall_self (by positivity),
      fun _ => ⟨by change -R ≤ 0; linarith, by change 0 ≤ R; linarith⟩⟩ hcont_df.norm
    have hmeas_box : MeasurableSet box3 := hbox3_cpt.isClosed.measurableSet
    have hfin_box : volume box3 < ⊤ := hbox3_cpt.measure_lt_top
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => ∑ k : Fin m, P k 0 (pack4 s x))
      (F' := fun s x => ∑ k : Fin m, partialDeriv (P k 0) 0 (pack4 s x))
      (bound := fun _ => ‖∑ k : Fin m, partialDeriv (P k 0) 0 (pack4 p₀.1 p₀.2)‖)
      (μ := volume.restrict box3) (s := Metric.ball t (δ / 2))
      (Metric.ball_mem_nhds t (by positivity))
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds t (by positivity)) fun s hs =>
        (hcont_f.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hs, hx⟩)).aestronglyMeasurable hmeas_box)
      ((hcont_f.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => ⟨Metric.mem_closedBall_self (by positivity), hx⟩)).integrableOn_compact hbox3_cpt)
      ((hcont_df.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => ⟨Metric.mem_closedBall_self (by positivity), hx⟩)).aestronglyMeasurable hmeas_box)
      (ae_restrict_of_forall_mem hmeas_box fun x hx s hs => by
        have hmemK : (s, x) ∈ Metric.closedBall t (δ / 2) ×ˢ box3 := ⟨Metric.ball_subset_closedBall hs, hx⟩
        exact hbound hmemK)
      (integrableOn_const (hs := hfin_box.ne))
      (ae_restrict_of_forall_mem hmeas_box fun x hx s hs => by
        have hmemU := hK_U (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩
        have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
          (((hP_sm k 0).contDiffAt (oU.mem_nhds hmemU)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_pack4_time s x))
        simpa [partialDeriv] using hsum_d)
    exact h.2
  have hE_le (t : ℝ) (ht : t ∈ Icc t₀ T) :
      ∫ x in box3, ∑ k : Fin m, partialDeriv (P k 0) 0 (pack4 t x) ≤ K * E t := by
    have hsp_zero (i : Fin 3) :
        ∫ x in box3, ∑ k : Fin m, partialDeriv (P k i.succ) i.succ (pack4 t x) = 0 := by
      have hint_k (k : Fin m) : IntegrableOn (fun x => partialDeriv (P k i.succ) i.succ (pack4 t x)) box3 :=
        (((partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hP_sm k i.succ) i.succ).continuousOn).comp
          (pack4_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun x hx => hbig_sub t ht x hx)).integrableOn_compact hbox3_cpt
      rw [integral_finsetSum _ fun k _ => hint_k k]
      refine Finset.sum_eq_zero fun k _ => ?_
      have heq_f : EqOn (fun x => partialDeriv (P k i.succ) i.succ (pack4 t x))
          (fun x => fderiv ℝ (fun y => P k i.succ (pack4 t y)) x (EuclideanSpace.single i 1)) box3 :=
        fun x hx => partialDeriv_space_eq_fderiv i
          (((hP_sm k i.succ).contDiffAt (oU.mem_nhds (hbig_sub t ht x hx))).differentiableAt one_ne_zero)
      rw [setIntegral_congr_fun hbox3_cpt.isClosed.measurableSet heq_f]
      refine integral_partial_box_zero hR i ?_ ?_
      · intro x hx
        have hmem := hbig_sub t ht x hx
        have hdiff_p := ((hP_sm k i.succ).contDiffAt (oU.mem_nhds hmem)).differentiableAt one_ne_zero
        have hdiff_pack : ContDiffAt ℝ 1 (fun y : Vec3 => pack4 t y) x :=
          ((pack4_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
        refine ⟨hdiff_p.comp x (hdiff_pack.differentiableAt one_ne_zero), ?_⟩
        have hc : ContinuousAt (fun y : Vec3 => partialDeriv (P k i.succ) i.succ (pack4 t y)) x :=
          ((partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hP_sm k i.succ) i.succ).continuousOn.continuousAt
            (oU.mem_nhds hmem)).comp hdiff_pack.continuousAt
        have hev : (fun y : Vec3 => fderiv ℝ (fun z => P k i.succ (pack4 t z)) y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
            (fun y : Vec3 => partialDeriv (P k i.succ) i.succ (pack4 t y)) := by
          filter_upwards [(oU.preimage (pack4_contDiff.continuous.comp
            (continuous_const.prodMk continuous_id))).mem_nhds hmem] with y hy
          exact (partialDeriv_space_eq_fderiv i
            (((hP_sm k i.succ).contDiffAt (oU.mem_nhds hy)).differentiableAt one_ne_zero)).symm
        exact hc.congr hev.symm
      · intro x hx hbd
        exact by simp [P, hχ_zero (hlat_pos t ht x hx hbd).le]
    have hdiv_int : ∫ x in box3, ∑ k : Fin m, partialDeriv (P k 0) 0 (pack4 t x) =
        ∫ x in box3, ∑ k : Fin m, ∑ a : Fin 4, partialDeriv (P k a) a (pack4 t x) := by
      have hswap : (fun x => ∑ k : Fin m, ∑ a : Fin 4, partialDeriv (P k a) a (pack4 t x)) =
          fun x => (∑ k : Fin m, partialDeriv (P k 0) 0 (pack4 t x)) +
            ∑ i : Fin 3, ∑ k : Fin m, partialDeriv (P k i.succ) i.succ (pack4 t x) := by
        ext x
        have h4 (k : Fin m) : ∑ a : Fin 4, partialDeriv (P k a) a (pack4 t x) =
            partialDeriv (P k 0) 0 (pack4 t x) +
              ∑ i : Fin 3, partialDeriv (P k i.succ) i.succ (pack4 t x) :=
          Fin.sum_univ_succ _
        simp_rw [h4, Finset.sum_add_distrib]
        congr 1; exact Finset.sum_comm
      rw [hswap, integral_add]
      · rw [integral_finsetSum Finset.univ (f := fun (i : Fin 3) x => ∑ k : Fin m, partialDeriv (P k i.succ) i.succ (pack4 t x))]
        · simp [hsp_zero]
        · intro (i : Fin 3) _
          exact ((continuousOn_finsetSum _ fun k _ =>
            (partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hP_sm k i.succ) i.succ).continuousOn).comp
            (pack4_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
            (fun x hx => hbig_sub t ht x hx)).integrableOn_compact hbox3_cpt
      · exact ((continuousOn_finsetSum _ fun k _ =>
          (partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hP_sm k 0) 0).continuousOn).comp
          (pack4_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun x hx => hbig_sub t ht x hx)).integrableOn_compact hbox3_cpt
      · exact (continuousOn_finsetSum _ fun i _ => (continuousOn_finsetSum _ fun k _ =>
          (partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hP_sm k i.succ) i.succ).continuousOn).comp
          (pack4_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun x hx => hbig_sub t ht x hx)).integrableOn_compact hbox3_cpt
    rw [hdiv_int, show K * E t = ∫ x in box3, K * ∑ k : Fin m, P k 0 (pack4 t x) from (integral_const_mul K _).symm]
    refine setIntegral_mono_on ?_ ?_ hbox3_cpt.isClosed.measurableSet (fun x hx => hdiv_le ht hx)
    · exact ((continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun a _ =>
        (partialDeriv_contDiffOn oU (show ContDiffOn ℝ (0 + 1) _ U by simpa using hP_sm k a) a).continuousOn).comp
        (pack4_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun x hx => hbig_sub t ht x hx)).integrableOn_compact hbox3_cpt
    · exact (((continuousOn_finsetSum _ fun k _ => (hP_sm k 0).continuousOn).comp
        (pack4_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun x hx => hbig_sub t ht x hx)).integrableOn_compact hbox3_cpt).const_mul K
  have hE_star_zero : E tstar = 0 :=
    gronwall_zero_of_deriv_le ht₀T htstar hE_zero hE_nonneg hE_deriv hE_le
  have hxstar_int : ∀ j : Fin 3, xstar j ∈ Ioo (-R) R := fun j =>
    ⟨lt_of_le_of_ne (hxstar j).1 fun heq => not_lt.2 hφstar.le
        (hlat_pos tstar htstar xstar hxstar ⟨j, by rw [← heq, abs_neg, abs_of_pos hR]⟩),
     lt_of_le_of_ne (hxstar j).2 fun heq => not_lt.2 hφstar.le
        (hlat_pos tstar htstar xstar hxstar ⟨j, by rw [heq, abs_of_pos hR]⟩)⟩
  have hf_zero : ∑ k : Fin m, P k 0 (pack4 tstar xstar) = 0 :=
    pointwise_zero_of_box_integral_zero hbox3_cpt
      ((continuousOn_finsetSum _ fun k _ => (hP_sm k 0).continuousOn).comp
        (pack4_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun x hx => hbig_sub tstar htstar x hx))
      (fun x hx => hP0_nonneg ⟨(tstar, x), ⟨htstar, hx⟩, rfl⟩)
      hE_star_zero hxstar_int
  have hχ_eq1 : χ (pack4 tstar xstar) = 1 :=
    hχ_one (le_neg_of_le_neg (min_le_right lam₀ (-φ (pack4 tstar xstar))))
  exact vec_zero_of_energy_zero hcmin_pos hχ_eq1
    (hP0_lower (y := pack4 tstar xstar) ⟨(tstar, xstar), ⟨htstar, hxstar⟩, rfl⟩) hf_zero

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
