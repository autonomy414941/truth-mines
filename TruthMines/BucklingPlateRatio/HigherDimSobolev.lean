import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Basic
import TruthMines.BucklingPlateRatio.HigherDimMomentSystem
import TruthMines.BucklingPlateRatio.PlanarSobolev

/-!
# Concrete $n$-Dimensional Sobolev Space $H^2_0(\Omega)$ and Integration-by-Parts Foundations

This module generalizes `PlanarSobolev.lean` to arbitrary Euclidean dimension `n : ℕ`
(`Eucl n := Fin n → ℝ`) and an arbitrary nonempty bounded open set $\Omega \subseteq \mathbb{R}^n$
(with no boundary regularity assumptions):

* Smoothness, Schwarz symmetry, product rules, compact-support containment, and Fubini + 1D
  Fundamental Theorem of Calculus zero-integral identities via `volume_preserving_piFinSuccAbove`
  for $n$-dimensional partial derivatives `partialDerivNd i`.
* Smooth compactly supported test space `SmoothCompactSupportNd n Ω` ($C^\infty_c(\Omega)$) and
  its $L^2(\Omega)^{1 + n + n^2}$ 2-jet closure `H2ZeroNd n Ω : Submodule ℝ (JetL2Nd n Ω)`.
* Nonemptiness of `H2ZeroNd n Ω` on any nonempty open set via `ContDiffBump`.
* Norm equivalence and strict positivity of the biharmonic form $a_\Omega$ and denominator forms
  $b_{\mathrm{B}}, b_{\mathrm{P}}$ on `H2ZeroNd n Ω` for $n \ge 1$.
* Continuous bounded-function multipliers `mulContLpNd` on $L^2(\Omega)$ for bounded $\Omega$.
-/

set_option autoImplicit false

namespace TruthMines.BucklingPlateRatio

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-- Concrete $n$-dimensional Euclidean space $\mathbb{R}^n$. -/
abbrev Eucl (n : ℕ) : Type := Fin n → ℝ

/-- Derivative index for 2-jets on $\mathbb{R}^n$: function value, gradient components, and
Hessian components. -/
inductive DerivOrderNd (n : ℕ) where
  | u
  | grad (i : Fin n)
  | hess (i j : Fin n)
  deriving DecidableEq

/-- Equivalence between `DerivOrderNd n` and `Unit ⊕ Fin n ⊕ (Fin n × Fin n)`. -/
def derivOrderNdEquiv (n : ℕ) : DerivOrderNd n ≃ Unit ⊕ Fin n ⊕ (Fin n × Fin n) where
  toFun
    | .u => Sum.inl ()
    | .grad i => Sum.inr (Sum.inl i)
    | .hess i j => Sum.inr (Sum.inr (i, j))
  invFun
    | Sum.inl () => .u
    | Sum.inr (Sum.inl i) => .grad i
    | Sum.inr (Sum.inr (i, j)) => .hess i j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | (i | ⟨i, j⟩) <;> rfl

instance (n : ℕ) : Fintype (DerivOrderNd n) :=
  Fintype.ofEquiv _ (derivOrderNdEquiv n).symm

theorem sum_derivOrderNd {n : ℕ} {M : Type*} [AddCommMonoid M] (f : DerivOrderNd n → M) :
    (∑ β : DerivOrderNd n, f β) =
      f .u + (∑ i : Fin n, f (.grad i)) + (∑ i : Fin n, ∑ j : Fin n, f (.hess i j)) := by
  rw [Fintype.sum_equiv (derivOrderNdEquiv n) f
    (fun x => match x with
      | Sum.inl () => f .u
      | Sum.inr (Sum.inl i) => f (.grad i)
      | Sum.inr (Sum.inr (i, j)) => f (.hess i j))
    (fun x => by cases x <;> rfl)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
  rw [add_assoc]

/-! ### Partial derivatives `partialDerivNd`, Schwarz symmetry, and compact support -/

/-- First partial derivative $\partial_i f(z) = Df(z)(e_i)$ on $\mathbb{R}^n$. -/
noncomputable def partialDerivNd {n : ℕ} (i : Fin n) (f : Eucl n → ℝ) (z : Eucl n) : ℝ :=
  fderiv ℝ f z (Pi.single i 1)

/-- Concrete partial derivative operator $\partial^\beta$ for `β : DerivOrderNd n`. -/
noncomputable def rawDerivNd {n : ℕ} : DerivOrderNd n → (Eucl n → ℝ) → (Eucl n → ℝ)
  | .u => fun f => f
  | .grad i => partialDerivNd i
  | .hess i j => fun f => partialDerivNd i (partialDerivNd j f)

theorem contDiff_partialDerivNd {n : ℕ} (i : Fin n) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (partialDerivNd i f) :=
  (hf.fderiv_right (m := smoothOrder) smoothOrder_add_one_le).clm_apply contDiff_const

theorem contDiff_rawDerivNd {n : ℕ} (β : DerivOrderNd n) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (rawDerivNd β f) := by
  cases β with
  | u => exact hf
  | grad i => exact contDiff_partialDerivNd i hf
  | hess i j => exact contDiff_partialDerivNd i (contDiff_partialDerivNd j hf)

theorem differentiable_of_smooth_nd {n : ℕ} {f : Eucl n → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    Differentiable ℝ f :=
  hf.differentiable smoothOrder_ne_zero

theorem partialDerivNd_zero {n : ℕ} (i : Fin n) :
    partialDerivNd i (0 : Eucl n → ℝ) = 0 := by
  funext z; simp [partialDerivNd]

theorem rawDerivNd_zero {n : ℕ} (β : DerivOrderNd n) :
    rawDerivNd β (0 : Eucl n → ℝ) = 0 := by
  cases β with
  | u => rfl
  | grad i => exact partialDerivNd_zero i
  | hess i j => simp [rawDerivNd, partialDerivNd_zero]

theorem partialDerivNd_add {n : ℕ} (i : Fin n) {f g : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    partialDerivNd i (fun z => f z + g z) = fun z => partialDerivNd i f z + partialDerivNd i g z := by
  funext z
  change fderiv ℝ (f + g) z (Pi.single i 1) = _
  rw [fderiv_add (hf z) (hg z)]
  rfl

theorem rawDerivNd_add {n : ℕ} (β : DerivOrderNd n) {f g : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g) :
    rawDerivNd β (f + g) = rawDerivNd β f + rawDerivNd β g := by
  have hdf := differentiable_of_smooth_nd hf
  have hdg := differentiable_of_smooth_nd hg
  cases β with
  | u => rfl
  | grad i => exact partialDerivNd_add i hdf hdg
  | hess i j =>
    have hdfj := differentiable_of_smooth_nd (contDiff_partialDerivNd j hf)
    have hdgj := differentiable_of_smooth_nd (contDiff_partialDerivNd j hg)
    change partialDerivNd i (partialDerivNd j (fun z => f z + g z)) = _
    rw [partialDerivNd_add j hdf hdg, partialDerivNd_add i hdfj hdgj]
    rfl

theorem partialDerivNd_const_smul {n : ℕ} (i : Fin n) (c : ℝ) {f : Eucl n → ℝ}
    (hf : Differentiable ℝ f) :
    partialDerivNd i (c • f) = c • partialDerivNd i f := by
  funext z
  simp [partialDerivNd, fderiv_const_smul (hf z)]

theorem partialDerivNd_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : Eucl n → ℝ}
    (hf : Differentiable ℝ f) :
    partialDerivNd i (fun z => c * f z) = fun z => c * partialDerivNd i f z :=
  partialDerivNd_const_smul i c hf

theorem rawDerivNd_smul {n : ℕ} (β : DerivOrderNd n) (c : ℝ) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    rawDerivNd β (c • f) = c • rawDerivNd β f := by
  have hdf := differentiable_of_smooth_nd hf
  cases β with
  | u => rfl
  | grad i => exact partialDerivNd_const_smul i c hdf
  | hess i j =>
    have hdfj := differentiable_of_smooth_nd (contDiff_partialDerivNd j hf)
    simp only [rawDerivNd, partialDerivNd_const_smul j c hdf, partialDerivNd_const_smul i c hdfj]

theorem partialDerivNd_sub {n : ℕ} (i : Fin n) {f g : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    partialDerivNd i (fun z => f z - g z) = fun z => partialDerivNd i f z - partialDerivNd i g z := by
  funext z
  change fderiv ℝ (f - g) z (Pi.single i 1) = _
  rw [fderiv_sub (hf z) (hg z)]
  rfl

theorem partialDerivNd_const {n : ℕ} (i : Fin n) (c : ℝ) :
    partialDerivNd i (fun _ : Eucl n => c) = fun _ => 0 := by
  funext z; simp [partialDerivNd]

theorem partialDerivNd_coord {n : ℕ} (i k : Fin n) :
    partialDerivNd i (fun z : Eucl n => z k) = fun _ => if k = i then 1 else 0 := by
  funext z
  have h : HasFDerivAt (fun w : Eucl n => w k) (ContinuousLinearMap.proj k) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt
  simp only [partialDerivNd, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]

theorem partialDerivNd_mul {n : ℕ} (i : Fin n) {f g : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : Eucl n) :
    partialDerivNd i (fun w => f w * g w) z =
      partialDerivNd i f z * g z + f z * partialDerivNd i g z := by
  change fderiv ℝ (f * g) z (Pi.single i 1) = _
  rw [fderiv_mul (hf z) (hg z)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    partialDerivNd]
  ring

/-- Schwarz symmetry of mixed second partial derivatives for $C^\infty$ functions on $\mathbb{R}^n$. -/
theorem partialDerivNd_comm {n : ℕ} (i j : Fin n) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    partialDerivNd i (partialDerivNd j f) = partialDerivNd j (partialDerivNd i f) := by
  funext z
  have hdiff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := smoothOrder) smoothOrder_add_one_le).differentiable smoothOrder_ne_zero
  let evalJ : (Eucl n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
  let evalI : (Eucl n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have h1 : HasFDerivAt (partialDerivNd j f) (evalJ.comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    evalJ.hasFDerivAt.comp z (hdiff z).hasFDerivAt
  have h2 : HasFDerivAt (partialDerivNd i f) (evalI.comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    evalI.hasFDerivAt.comp z (hdiff z).hasFDerivAt
  dsimp only [partialDerivNd]
  rw [h1.fderiv, h2.fderiv]
  exact hf.contDiffAt.isSymmSndFDerivAt minSmoothness_two_le_smoothOrder
    (Pi.single i 1) (Pi.single j 1)

theorem insertNth_eq_add_smul {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    i.insertNth t y = i.insertNth 0 y + t • (Pi.single i (1 : ℝ) : Eucl (m + 1)) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [Fin.insertNth_apply_same, Pi.single_eq_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Fin.insertNth_apply_succAbove]

theorem hasDerivAt_insertNth {m : ℕ} (i : Fin (m + 1)) {f : Eucl (m + 1) → ℝ}
    (hf : Differentiable ℝ f) (t : ℝ) (y : Fin m → ℝ) :
    HasDerivAt (fun s => f (i.insertNth s y)) (partialDerivNd i f (i.insertNth t y)) t := by
  have hg : HasDerivAt (fun s : ℝ => i.insertNth 0 y + s • (Pi.single i (1 : ℝ) : Eucl (m + 1)))
      (0 + (1 : ℝ) • (Pi.single i (1 : ℝ) : Eucl (m + 1))) t :=
    (hasDerivAt_const t (i.insertNth 0 y)).add
      ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Eucl (m + 1)))
  rw [zero_add, one_smul] at hg
  have hg' : HasDerivAt (fun s : ℝ => i.insertNth s y) (Pi.single i (1 : ℝ) : Eucl (m + 1)) t := by
    convert hg using 1
    funext s
    exact insertNth_eq_add_smul i s y
  exact (hf (i.insertNth t y)).hasFDerivAt.comp_hasDerivAt t hg'

theorem hasDerivAt_update_nd {n : ℕ} (i : Fin n) {f : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (z : Eucl n) (t : ℝ) :
    HasDerivAt (fun s => f (Function.update z i s))
      (partialDerivNd i f (Function.update z i t)) t := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hupd : ∀ s : ℝ, Function.update z i s = i.insertNth s (i.removeNth z) := by
      intro s
      ext j
      by_cases hj : j = i
      · subst hj; simp [Function.update_self, Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
    simp_rw [hupd]
    exact hasDerivAt_insertNth i hf t (i.removeNth z)

theorem tsupport_mul_left_subset_nd {n : ℕ} (f g : Eucl n → ℝ) :
    tsupport (fun z => f z * g z) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  exact subset_tsupport f (left_ne_zero_of_mul hz)

theorem tsupport_mul_right_subset_nd {n : ℕ} (f g : Eucl n → ℝ) :
    tsupport (fun z => f z * g z) ⊆ tsupport g := by
  refine closure_minimal ?_ (isClosed_tsupport g)
  intro z hz
  exact subset_tsupport g (right_ne_zero_of_mul hz)

theorem fderiv_eq_zero_outside_tsupport_nd {n : ℕ} {f : Eucl n → ℝ} {z : Eucl n}
    (hz : z ∉ tsupport f) : fderiv ℝ f z = 0 := by
  have hev : f =ᶠ[nhds z] (0 : Eucl n → ℝ) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hz, ?_⟩
    intro w hw
    exact apply_eq_zero_of_nmem_tsupport hw
  exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev |>.fderiv

theorem tsupport_partialDerivNd_subset {n : ℕ} (i : Fin n) (f : Eucl n → ℝ) :
    tsupport (partialDerivNd i f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  by_contra hnot
  apply hz
  simp [partialDerivNd, fderiv_eq_zero_outside_tsupport_nd hnot]

theorem tsupport_rawDerivNd_subset {n : ℕ} (β : DerivOrderNd n) (f : Eucl n → ℝ) :
    tsupport (rawDerivNd β f) ⊆ tsupport f := by
  cases β with
  | u => exact Set.Subset.rfl
  | grad i => exact tsupport_partialDerivNd_subset i f
  | hess i j => exact (tsupport_partialDerivNd_subset i _).trans (tsupport_partialDerivNd_subset j f)

theorem hasCompactSupport_partialDerivNd {n : ℕ} (i : Fin n) {f : Eucl n → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (partialDerivNd i f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (partialDerivNd i f)).trans (tsupport_partialDerivNd_subset i f))

theorem hasCompactSupport_rawDerivNd {n : ℕ} (β : DerivOrderNd n) {f : Eucl n → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (rawDerivNd β f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (rawDerivNd β f)).trans (tsupport_rawDerivNd_subset β f))

theorem norm_eucl_coord_lt {n : ℕ} {z : Eucl n} {R : ℝ} (hz : z ∈ Metric.ball (0 : Eucl n) R)
    (i : Fin n) : |z i| < R := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact lt_of_le_of_lt (norm_le_pi_norm z i) hz

theorem integral_partialDerivNd_eq_zero {n : ℕ} (i : Fin n) {Ψ : Eucl n → ℝ}
    (hΨ : ContDiff ℝ smoothOrder Ψ) (hcomp : HasCompactSupport Ψ) :
    (∫ z : Eucl n, partialDerivNd i Ψ z) = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    obtain ⟨R, hRpos, hball⟩ := hcomp.isBounded.subset_ball_lt 0 (0 : Eucl (m + 1))
    have hvanΨ : ∀ (t : ℝ) (y : Fin m → ℝ), R ≤ |t| → Ψ (i.insertNth t y) = 0 := by
      intro t y ht
      apply apply_eq_zero_of_nmem_tsupport
      intro hmem
      have hb := norm_eucl_coord_lt (hball hmem) i
      rw [Fin.insertNth_apply_same] at hb
      linarith
    have hvand : ∀ (t : ℝ) (y : Fin m → ℝ), R ≤ |t| →
        partialDerivNd i Ψ (i.insertNth t y) = 0 := by
      intro t y ht
      apply apply_eq_zero_of_nmem_tsupport
      intro hmem
      have hb := norm_eucl_coord_lt (hball (tsupport_partialDerivNd_subset i Ψ hmem)) i
      rw [Fin.insertNth_apply_same] at hb
      linarith
    have hint : Integrable (partialDerivNd i Ψ) (volume : Measure (Eucl (m + 1))) :=
      (contDiff_partialDerivNd i hΨ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_partialDerivNd i hcomp)
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    rw [← MeasurePreserving.integral_comp' hmp (g := partialDerivNd i Ψ)]
    have hint' : Integrable (fun p : ℝ × (Fin m → ℝ) => partialDerivNd i Ψ (i.insertNth p.1 p.2))
        (volume : Measure (ℝ × (Fin m → ℝ))) := by
      rw [Measure.volume_eq_prod]
      exact (hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ i).symm.measurableEmbedding).mpr hint
    rw [Measure.volume_eq_prod ℝ (Fin m → ℝ)] at hint' ⊢
    change (∫ p : ℝ × (Fin m → ℝ), partialDerivNd i Ψ (i.insertNth p.1 p.2) ∂(volume.prod volume)) = 0
    rw [integral_prod_symm _ hint']
    have hslice : ∀ y : Fin m → ℝ, (∫ t : ℝ, partialDerivNd i Ψ (i.insertNth t y)) = 0 := by
      intro y
      rw [integral_real_eq_intervalIntegral_of_vanish (le_of_lt hRpos)
        (fun t ht => hvand t y ht)]
      have hcont : Continuous (fun t : ℝ => partialDerivNd i Ψ (i.insertNth t y)) := by
        refine (contDiff_partialDerivNd i hΨ).continuous.comp ?_
        rw [continuous_pi_iff]
        intro j
        by_cases hj : j = i
        · rw [hj]; simp only [Fin.insertNth_apply_same]; exact continuous_id
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simpa [Fin.insertNth_apply_succAbove] using continuous_const
      have hderiv : ∀ t ∈ Set.uIcc (-R) R,
          HasDerivAt (fun s => Ψ (i.insertNth s y)) (partialDerivNd i Ψ (i.insertNth t y)) t :=
        fun t _ => hasDerivAt_insertNth i (differentiable_of_smooth_nd hΨ) t y
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-R) R)]
      have hR1 : Ψ (i.insertNth R y) = 0 := hvanΨ R y (by rw [abs_of_pos hRpos])
      have hR2 : Ψ (i.insertNth (-R) y) = 0 := hvanΨ (-R) y (by rw [abs_neg, abs_of_pos hRpos])
      rw [hR1, hR2, sub_self]
    simp [hslice]

theorem setIntegral_eq_global_of_tsupport_subset_nd {n : ℕ} {Ω : Set (Eucl n)} {Ψ : Eucl n → ℝ}
    (hsub : tsupport Ψ ⊆ Ω) :
    (∫ z in Ω, Ψ z) = ∫ z : Eucl n, Ψ z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  exact apply_eq_zero_of_nmem_tsupport (fun hmem => hz (hsub hmem))

theorem setIntegral_partialDerivNd_eq_zero {n : ℕ} (i : Fin n) {Ω : Set (Eucl n)} {Ψ : Eucl n → ℝ}
    (hΨ : ContDiff ℝ smoothOrder Ψ) (hcomp : HasCompactSupport Ψ) (hsub : tsupport Ψ ⊆ Ω) :
    (∫ z in Ω, partialDerivNd i Ψ z) = 0 := by
  rw [setIntegral_eq_global_of_tsupport_subset_nd ((tsupport_partialDerivNd_subset i Ψ).trans hsub)]
  exact integral_partialDerivNd_eq_zero i hΨ hcomp

/-! ### Test space `SmoothCompactSupportNd n Ω`, `JetL2Nd n Ω`, and `H2ZeroNd n Ω` -/

/-- Smooth test function $\varphi \in C^\infty_c(\Omega)$ whose closed support lies inside $\Omega$. -/
structure SmoothCompactSupportNd (n : ℕ) (Ω : Set (Eucl n)) where
  toFun : Eucl n → ℝ
  smooth : ContDiff ℝ smoothOrder toFun
  compactSupport : HasCompactSupport toFun
  tsupport_subset : tsupport toFun ⊆ Ω

namespace SmoothCompactSupportNd

def zero (n : ℕ) (Ω : Set (Eucl n)) : SmoothCompactSupportNd n Ω where
  toFun := 0
  smooth := contDiff_const
  compactSupport := HasCompactSupport.zero
  tsupport_subset := by simp

def add {n : ℕ} {Ω : Set (Eucl n)} (φ ψ : SmoothCompactSupportNd n Ω) :
    SmoothCompactSupportNd n Ω where
  toFun := φ.toFun + ψ.toFun
  smooth := φ.smooth.add ψ.smooth
  compactSupport := φ.compactSupport.add ψ.compactSupport
  tsupport_subset := (tsupport_add φ.toFun ψ.toFun).trans
    (Set.union_subset φ.tsupport_subset ψ.tsupport_subset)

def smul {n : ℕ} {Ω : Set (Eucl n)} (c : ℝ) (φ : SmoothCompactSupportNd n Ω) :
    SmoothCompactSupportNd n Ω where
  toFun := c • φ.toFun
  smooth := contDiff_const.smul φ.smooth
  compactSupport := φ.compactSupport.smul_left
  tsupport_subset := (tsupport_smul_subset_right (fun _ : Eucl n => c) φ.toFun).trans
    φ.tsupport_subset

/-- Apply $\partial_i$ to $\varphi \in C^\infty_c(\Omega)$, staying in $C^\infty_c(\Omega)$. -/
noncomputable def deriv {n : ℕ} {Ω : Set (Eucl n)} (i : Fin n) (φ : SmoothCompactSupportNd n Ω) :
    SmoothCompactSupportNd n Ω where
  toFun := partialDerivNd i φ.toFun
  smooth := contDiff_partialDerivNd i φ.smooth
  compactSupport := hasCompactSupport_partialDerivNd i φ.compactSupport
  tsupport_subset := (tsupport_partialDerivNd_subset i φ.toFun).trans φ.tsupport_subset

/-- Multiply $\varphi \in C^\infty_c(\Omega)$ by any smooth function $w \in C^\infty(\mathbb{R}^n)$. -/
def mulSmooth {n : ℕ} {Ω : Set (Eucl n)} {w : Eucl n → ℝ} (hw : ContDiff ℝ smoothOrder w)
    (φ : SmoothCompactSupportNd n Ω) : SmoothCompactSupportNd n Ω where
  toFun := fun z => w z * φ.toFun z
  smooth := hw.mul φ.smooth
  compactSupport := φ.compactSupport.mul_left
  tsupport_subset := (tsupport_mul_right_subset_nd w φ.toFun).trans φ.tsupport_subset

theorem memLp_rawDeriv {n : ℕ} {Ω : Set (Eucl n)} (φ : SmoothCompactSupportNd n Ω)
    (β : DerivOrderNd n) :
    MemLp (rawDerivNd β φ.toFun) 2 (volume.restrict Ω) :=
  ((contDiff_rawDerivNd β φ.smooth).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_rawDerivNd β φ.compactSupport)).restrict Ω

end SmoothCompactSupportNd

/-- Ambient complete real Hilbert space $L^2(\Omega)^{1 + n + n^2}$ of 2-jets on $\Omega$. -/
abbrev JetL2Nd (n : ℕ) (Ω : Set (Eucl n)) : Type :=
  PiLp 2 (fun _ : DerivOrderNd n => Lp ℝ 2 (volume.restrict Ω))

/-- Map $\varphi \in C^\infty_c(\Omega)$ to its concrete 2-jet in `JetL2Nd n Ω`. -/
noncomputable def smoothJetLpNd (n : ℕ) (Ω : Set (Eucl n)) (φ : SmoothCompactSupportNd n Ω) :
    JetL2Nd n Ω :=
  WithLp.toLp 2 (fun β : DerivOrderNd n => (φ.memLp_rawDeriv β).toLp (rawDerivNd β φ.toFun))

theorem smoothJetLpNd_apply (n : ℕ) (Ω : Set (Eucl n)) (φ : SmoothCompactSupportNd n Ω)
    (β : DerivOrderNd n) :
    (smoothJetLpNd n Ω φ).ofLp β = (φ.memLp_rawDeriv β).toLp (rawDerivNd β φ.toFun) :=
  rfl

theorem smoothJetLpNd_zero (n : ℕ) (Ω : Set (Eucl n)) :
    smoothJetLpNd n Ω (SmoothCompactSupportNd.zero n Ω) = 0 := by
  apply PiLp.ext
  intro β
  rw [PiLp.zero_apply, smoothJetLpNd_apply, Lp.ext_iff]
  filter_upwards [((SmoothCompactSupportNd.zero n Ω).memLp_rawDeriv β).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz1 hz2
  rw [hz1, hz2]
  change rawDerivNd β (0 : Eucl n → ℝ) z = 0
  rw [rawDerivNd_zero]; rfl

theorem smoothJetLpNd_add (n : ℕ) (Ω : Set (Eucl n)) (φ ψ : SmoothCompactSupportNd n Ω) :
    smoothJetLpNd n Ω (φ.add ψ) = smoothJetLpNd n Ω φ + smoothJetLpNd n Ω ψ := by
  apply PiLp.ext
  intro β
  rw [PiLp.add_apply, smoothJetLpNd_apply, smoothJetLpNd_apply, smoothJetLpNd_apply,
    ← MemLp.toLp_add (φ.memLp_rawDeriv β) (ψ.memLp_rawDeriv β)]
  apply MemLp.toLp_congr
  filter_upwards with z
  change rawDerivNd β (φ.toFun + ψ.toFun) z = _
  rw [rawDerivNd_add β φ.smooth ψ.smooth]

theorem smoothJetLpNd_smul (n : ℕ) (Ω : Set (Eucl n)) (c : ℝ) (φ : SmoothCompactSupportNd n Ω) :
    smoothJetLpNd n Ω (φ.smul c) = c • smoothJetLpNd n Ω φ := by
  apply PiLp.ext
  intro β
  rw [PiLp.smul_apply, smoothJetLpNd_apply, smoothJetLpNd_apply,
    ← MemLp.toLp_const_smul c (φ.memLp_rawDeriv β)]
  apply MemLp.toLp_congr
  filter_upwards with z
  change rawDerivNd β (c • φ.toFun) z = _
  rw [rawDerivNd_smul β c φ.smooth]

/-- Dense linear subspace of smooth compactly supported 2-jets inside `JetL2Nd n Ω`. -/
noncomputable def smoothJetSubmoduleNd (n : ℕ) (Ω : Set (Eucl n)) :
    Submodule ℝ (JetL2Nd n Ω) where
  carrier := Set.range (smoothJetLpNd n Ω)
  zero_mem' := ⟨SmoothCompactSupportNd.zero n Ω, smoothJetLpNd_zero n Ω⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ.add ψ, smoothJetLpNd_add n Ω φ ψ⟩
  smul_mem' := by
    rintro c _ ⟨φ, rfl⟩
    exact ⟨φ.smul c, smoothJetLpNd_smul n Ω c φ⟩

/-- The Sobolev space $H^2_0(\Omega) := \overline{C^\infty_c(\Omega)}^{\|\cdot\|_{H^2(\Omega)}}$
in $\mathbb{R}^n$. -/
noncomputable def H2ZeroNd (n : ℕ) (Ω : Set (Eucl n)) : Submodule ℝ (JetL2Nd n Ω) :=
  (smoothJetSubmoduleNd n Ω).topologicalClosure

noncomputable instance (n : ℕ) (Ω : Set (Eucl n)) : CompleteSpace ↥(H2ZeroNd n Ω) :=
  (Submodule.isClosed_topologicalClosure (smoothJetSubmoduleNd n Ω)).completeSpace_coe

theorem smoothJetLpNd_mem_h2ZeroNd (n : ℕ) (Ω : Set (Eucl n)) (φ : SmoothCompactSupportNd n Ω) :
    smoothJetLpNd n Ω φ ∈ H2ZeroNd n Ω :=
  Submodule.le_topologicalClosure (smoothJetSubmoduleNd n Ω) ⟨φ, rfl⟩

theorem h2ZeroNd_eq_of_smooth {n : ℕ} {Ω : Set (Eucl n)} {E : Type*} [TopologicalSpace E] [T2Space E]
    {F G : JetL2Nd n Ω → E} (hF : Continuous F) (hG : Continuous G)
    (hsmooth : ∀ φ : SmoothCompactSupportNd n Ω, F (smoothJetLpNd n Ω φ) = G (smoothJetLpNd n Ω φ)) :
    ∀ u : H2ZeroNd n Ω, F u.1 = G u.1 := by
  intro ⟨u, hu⟩
  have hsub : (H2ZeroNd n Ω : Set (JetL2Nd n Ω)) ⊆ {x | F x = G x} := by
    apply closure_minimal _ (isClosed_eq hF hG)
    rintro _ ⟨φ, rfl⟩
    exact hsmooth φ
  exact hsub hu

theorem h2ZeroNd_le_of_smooth {n : ℕ} {Ω : Set (Eucl n)} {F G : JetL2Nd n Ω → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hsmooth : ∀ φ : SmoothCompactSupportNd n Ω, F (smoothJetLpNd n Ω φ) ≤ G (smoothJetLpNd n Ω φ)) :
    ∀ u : H2ZeroNd n Ω, F u.1 ≤ G u.1 := by
  intro ⟨u, hu⟩
  have hsub : (H2ZeroNd n Ω : Set (JetL2Nd n Ω)) ⊆ {x | F x ≤ G x} := by
    apply closure_minimal _ (isClosed_le hF hG)
    rintro _ ⟨φ, rfl⟩
    exact hsmooth φ
  exact hsub hu

theorem exists_nonzero_h2ZeroNd {n : ℕ} {Ω : Set (Eucl n)} (hopen : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : H2ZeroNd n Ω, u ≠ 0 := by
  rcases hne with ⟨z0, hz0⟩
  obtain ⟨R, hRpos, hball⟩ := Metric.isOpen_iff.mp hopen z0 hz0
  let bump : ContDiffBump z0 :=
    { rIn := R / 4
      rOut := R / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have htsup_closed : tsupport (bump : Eucl n → ℝ) ⊆ Metric.closedBall z0 (R / 2) := by
    rw [tsupport, ContDiffBump.support_eq]
    exact Metric.closure_ball_subset_closedBall
  have hclosed_ball : Metric.closedBall z0 (R / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let φ : SmoothCompactSupportNd n Ω :=
    { toFun := bump
      smooth := bump.contDiff (n := (⊤ : ℕ∞))
      compactSupport := bump.hasCompactSupport
      tsupport_subset := htsup_closed.trans hclosed_ball }
  refine ⟨⟨smoothJetLpNd n Ω φ, smoothJetLpNd_mem_h2ZeroNd n Ω φ⟩, ?_⟩
  intro hzero
  have hjet0 : smoothJetLpNd n Ω φ = 0 := Subtype.ext_iff.mp hzero
  have hu0 : (smoothJetLpNd n Ω φ).ofLp .u = 0 := by rw [hjet0, PiLp.zero_apply]
  have hae0 : ∀ᵐ z ∂(volume.restrict Ω), φ.toFun z = 0 := by
    have h1 := (φ.memLp_rawDeriv .u).coeFn_toLp
    rw [← smoothJetLpNd_apply, hu0] at h1
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz1 hz2
    exact hz1.symm.trans hz2
  have hsmall_sub : Metric.ball z0 (R / 4) ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hclosed_ball
  have hone : ∀ z ∈ Metric.ball z0 (R / 4), φ.toFun z = 1 :=
    fun z hz => bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have hmeas_zero : (volume.restrict Ω) (Metric.ball z0 (R / 4)) = 0 := by
    refine measure_mono_null ?_ hae0
    intro z hz
    change ¬(φ.toFun z = 0)
    rw [hone z hz]
    norm_num
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_self_of_subset_left hsmall_sub] at hmeas_zero
  exact absurd hmeas_zero (ne_of_gt (Metric.measure_ball_pos volume z0 (by linarith)))

/-! ### Bilinear forms `aFormJetNd`, `bFormJetNd`, `aFormH2Nd`, `bFormH2Nd` and Lemma 2.1 -/

/-- Laplacian component $\sum_{i=1}^n \partial_i^2 f$ in $L^2(\Omega)$. -/
noncomputable def laplacianJetNd {n : ℕ} {Ω : Set (Eucl n)} (f : JetL2Nd n Ω) :
    Lp ℝ 2 (volume.restrict Ω) :=
  ∑ i : Fin n, f.ofLp (.hess i i)

/-- Biharmonic bilinear form $a_\Omega(f, g) = \langle \Delta f, \Delta g\rangle_{L^2(\Omega)}$. -/
noncomputable def aFormJetNd {n : ℕ} (Ω : Set (Eucl n)) (f g : JetL2Nd n Ω) : ℝ :=
  ⟪laplacianJetNd f, laplacianJetNd g⟫

/-- Denominator bilinear form $b_\Omega(f, g)$ (`∫ ∇f · ∇g` for `.buckling`, `∫ f g` for `.plate`). -/
noncomputable def bFormJetNd {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f g : JetL2Nd n Ω) : ℝ :=
  match kind with
  | .buckling => ∑ i : Fin n, ⟪f.ofLp (.grad i), g.ofLp (.grad i)⟫
  | .plate => ⟪f.ofLp .u, g.ofLp .u⟫

/-- Biharmonic bilinear form restricted to $H^2_0(\Omega)$. -/
noncomputable def aFormH2Nd {n : ℕ} (Ω : Set (Eucl n)) (f g : H2ZeroNd n Ω) : ℝ :=
  aFormJetNd Ω f.1 g.1

/-- Denominator bilinear form restricted to $H^2_0(\Omega)$. -/
noncomputable def bFormH2Nd {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f g : H2ZeroNd n Ω) : ℝ :=
  bFormJetNd Ω kind f.1 g.1

theorem continuous_ofLp_apply_nd {n : ℕ} (Ω : Set (Eucl n)) (β : DerivOrderNd n) :
    Continuous (fun f : JetL2Nd n Ω => f.ofLp β) :=
  PiLp.continuous_apply 2 (fun _ : DerivOrderNd n => Lp ℝ 2 (volume.restrict Ω)) β

theorem continuous_laplacianJetNd {n : ℕ} (Ω : Set (Eucl n)) :
    Continuous (fun f : JetL2Nd n Ω => laplacianJetNd f) := by
  unfold laplacianJetNd
  exact continuous_finsetSum Finset.univ (fun i _ => continuous_ofLp_apply_nd Ω (.hess i i))

theorem continuous_aFormJetNd_diag {n : ℕ} (Ω : Set (Eucl n)) :
    Continuous (fun f : JetL2Nd n Ω => aFormJetNd Ω f f) := by
  unfold aFormJetNd
  exact continuous_inner.comp ((continuous_laplacianJetNd Ω).prodMk (continuous_laplacianJetNd Ω))

theorem continuous_bFormJetNd_diag {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) :
    Continuous (fun f : JetL2Nd n Ω => bFormJetNd Ω kind f f) := by
  cases kind with
  | buckling =>
    unfold bFormJetNd
    exact continuous_finsetSum Finset.univ (fun i _ =>
      continuous_inner.comp ((continuous_ofLp_apply_nd Ω (.grad i)).prodMk
        (continuous_ofLp_apply_nd Ω (.grad i))))
  | plate =>
    unfold bFormJetNd
    exact continuous_inner.comp ((continuous_ofLp_apply_nd Ω .u).prodMk
      (continuous_ofLp_apply_nd Ω .u))

theorem aFormJetNd_symm {n : ℕ} (Ω : Set (Eucl n)) (f g : JetL2Nd n Ω) :
    aFormJetNd Ω f g = aFormJetNd Ω g f :=
  real_inner_comm _ _

theorem bFormJetNd_symm {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f g : JetL2Nd n Ω) :
    bFormJetNd Ω kind f g = bFormJetNd Ω kind g f := by
  cases kind with
  | buckling =>
    unfold bFormJetNd
    refine Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)
  | plate => exact real_inner_comm _ _

theorem aFormJetNd_self_nonneg {n : ℕ} (Ω : Set (Eucl n)) (f : JetL2Nd n Ω) :
    0 ≤ aFormJetNd Ω f f :=
  real_inner_self_nonneg

theorem bFormJetNd_self_nonneg {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f : JetL2Nd n Ω) :
    0 ≤ bFormJetNd Ω kind f f := by
  cases kind with
  | buckling =>
    unfold bFormJetNd
    exact Finset.sum_nonneg (fun _ _ => real_inner_self_nonneg)
  | plate => exact real_inner_self_nonneg

theorem laplacianJetNd_add {n : ℕ} {Ω : Set (Eucl n)} (f1 f2 : JetL2Nd n Ω) :
    laplacianJetNd (f1 + f2) = laplacianJetNd f1 + laplacianJetNd f2 := by
  unfold laplacianJetNd
  simp only [PiLp.add_apply, Finset.sum_add_distrib]

theorem laplacianJetNd_smul {n : ℕ} {Ω : Set (Eucl n)} (c : ℝ) (f : JetL2Nd n Ω) :
    laplacianJetNd (c • f) = c • laplacianJetNd f := by
  unfold laplacianJetNd
  simp only [PiLp.smul_apply, ← Finset.smul_sum]

theorem aFormJetNd_add_left {n : ℕ} (Ω : Set (Eucl n)) (f1 f2 g : JetL2Nd n Ω) :
    aFormJetNd Ω (f1 + f2) g = aFormJetNd Ω f1 g + aFormJetNd Ω f2 g := by
  unfold aFormJetNd
  rw [laplacianJetNd_add, inner_add_left]

theorem aFormJetNd_add_right {n : ℕ} (Ω : Set (Eucl n)) (f g1 g2 : JetL2Nd n Ω) :
    aFormJetNd Ω f (g1 + g2) = aFormJetNd Ω f g1 + aFormJetNd Ω f g2 := by
  rw [aFormJetNd_symm, aFormJetNd_add_left, aFormJetNd_symm Ω g1 f, aFormJetNd_symm Ω g2 f]

theorem bFormJetNd_add_left {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f1 f2 g : JetL2Nd n Ω) :
    bFormJetNd Ω kind (f1 + f2) g = bFormJetNd Ω kind f1 g + bFormJetNd Ω kind f2 g := by
  cases kind with
  | buckling =>
    unfold bFormJetNd
    simp only [PiLp.add_apply, inner_add_left, Finset.sum_add_distrib]
  | plate =>
    unfold bFormJetNd
    simp only [PiLp.add_apply, inner_add_left]

theorem bFormJetNd_add_right {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f g1 g2 : JetL2Nd n Ω) :
    bFormJetNd Ω kind f (g1 + g2) = bFormJetNd Ω kind f g1 + bFormJetNd Ω kind f g2 := by
  rw [bFormJetNd_symm, bFormJetNd_add_left, bFormJetNd_symm Ω kind g1 f, bFormJetNd_symm Ω kind g2 f]

theorem aFormJetNd_smul_left {n : ℕ} (Ω : Set (Eucl n)) (c : ℝ) (f g : JetL2Nd n Ω) :
    aFormJetNd Ω (c • f) g = c * aFormJetNd Ω f g := by
  unfold aFormJetNd
  rw [laplacianJetNd_smul, real_inner_smul_left]

theorem aFormJetNd_smul_right {n : ℕ} (Ω : Set (Eucl n)) (c : ℝ) (f g : JetL2Nd n Ω) :
    aFormJetNd Ω f (c • g) = c * aFormJetNd Ω f g := by
  rw [aFormJetNd_symm, aFormJetNd_smul_left, aFormJetNd_symm]

theorem bFormJetNd_smul_left {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (c : ℝ)
    (f g : JetL2Nd n Ω) :
    bFormJetNd Ω kind (c • f) g = c * bFormJetNd Ω kind f g := by
  cases kind with
  | buckling =>
    unfold bFormJetNd
    simp only [PiLp.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
  | plate =>
    unfold bFormJetNd
    simp only [PiLp.smul_apply, real_inner_smul_left]

theorem bFormJetNd_smul_right {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (c : ℝ)
    (f g : JetL2Nd n Ω) :
    bFormJetNd Ω kind f (c • g) = c * bFormJetNd Ω kind f g := by
  rw [bFormJetNd_symm, bFormJetNd_smul_left, bFormJetNd_symm]

theorem aFormJetNd_sub_self {n : ℕ} (Ω : Set (Eucl n)) (f g : JetL2Nd n Ω) :
    aFormJetNd Ω (f - g) (f - g) =
      aFormJetNd Ω f f - 2 * aFormJetNd Ω f g + aFormJetNd Ω g g := by
  have hsub : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub, aFormJetNd_add_left, aFormJetNd_add_right, aFormJetNd_add_right,
    aFormJetNd_smul_left, aFormJetNd_smul_left, aFormJetNd_smul_right, aFormJetNd_smul_right,
    aFormJetNd_symm Ω g f]
  ring

theorem bFormJetNd_sub_self {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f g : JetL2Nd n Ω) :
    bFormJetNd Ω kind (f - g) (f - g) =
      bFormJetNd Ω kind f f - 2 * bFormJetNd Ω kind f g + bFormJetNd Ω kind g g := by
  have hsub : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub, bFormJetNd_add_left, bFormJetNd_add_right, bFormJetNd_add_right,
    bFormJetNd_smul_left, bFormJetNd_smul_left, bFormJetNd_smul_right, bFormJetNd_smul_right,
    bFormJetNd_symm Ω kind g f]
  ring

theorem aFormJetNd_add_self {n : ℕ} (Ω : Set (Eucl n)) (f g : JetL2Nd n Ω) :
    aFormJetNd Ω (f + g) (f + g) =
      aFormJetNd Ω f f + 2 * aFormJetNd Ω f g + aFormJetNd Ω g g := by
  rw [aFormJetNd_add_left, aFormJetNd_add_right, aFormJetNd_add_right, aFormJetNd_symm Ω g f]
  ring

theorem bFormJetNd_add_self {n : ℕ} (Ω : Set (Eucl n)) (kind : ProblemKind) (f g : JetL2Nd n Ω) :
    bFormJetNd Ω kind (f + g) (f + g) =
      bFormJetNd Ω kind f f + 2 * bFormJetNd Ω kind f g + bFormJetNd Ω kind g g := by
  rw [bFormJetNd_add_left, bFormJetNd_add_right, bFormJetNd_add_right, bFormJetNd_symm Ω kind g f]
  ring

theorem inner_toLp_eq_setIntegral_nd {n : ℕ} {Ω : Set (Eucl n)} {f g : Eucl n → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ z in Ω, f z * g z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hfz hgz
  simp [hfz, hgz, mul_comm]

theorem inner_smoothJetNd_apply {n : ℕ} (Ω : Set (Eucl n)) (φ ψ : SmoothCompactSupportNd n Ω)
    (β δ : DerivOrderNd n) :
    ⟪(smoothJetLpNd n Ω φ).ofLp β, (smoothJetLpNd n Ω ψ).ofLp δ⟫ =
      ∫ z in Ω, rawDerivNd β φ.toFun z * rawDerivNd δ ψ.toFun z :=
  inner_toLp_eq_setIntegral_nd (φ.memLp_rawDeriv β) (ψ.memLp_rawDeriv δ)

theorem norm_sq_smoothJetNd_apply {n : ℕ} (Ω : Set (Eucl n)) (φ : SmoothCompactSupportNd n Ω)
    (β : DerivOrderNd n) :
    ‖(smoothJetLpNd n Ω φ).ofLp β‖ ^ 2 = ∫ z in Ω, (rawDerivNd β φ.toFun z) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_smoothJetNd_apply]
  congr 1
  funext z
  ring

/-- Weak derivative integration by parts on $H^2_0(\Omega)$ against $\psi \in C^\infty_c(\Omega)$:
`⟪u_{grad i}, ψ_u⟫ = -⟪u_u, (ψ.deriv i)_u⟫`. -/
theorem inner_h2ZeroNd_grad_smooth {n : ℕ} (Ω : Set (Eucl n)) (i : Fin n)
    (u : H2ZeroNd n Ω) (ψ : SmoothCompactSupportNd n Ω) :
    ⟪u.1.ofLp (.grad i), (smoothJetLpNd n Ω ψ).ofLp .u⟫ =
      -⟪u.1.ofLp .u, (smoothJetLpNd n Ω (ψ.deriv i)).ofLp .u⟫ := by
  revert u
  apply h2ZeroNd_eq_of_smooth
    (F := fun f => ⟪f.ofLp (.grad i), (smoothJetLpNd n Ω ψ).ofLp .u⟫)
    (G := fun f => -⟪f.ofLp .u, (smoothJetLpNd n Ω (ψ.deriv i)).ofLp .u⟫)
  · exact continuous_inner.comp ((continuous_ofLp_apply_nd Ω (.grad i)).prodMk continuous_const)
  · exact (continuous_inner.comp ((continuous_ofLp_apply_nd Ω .u).prodMk continuous_const)).neg
  · intro φ
    rw [inner_smoothJetNd_apply, inner_smoothJetNd_apply]
    let Ψ : Eucl n → ℝ := fun z => φ.toFun z * ψ.toFun z
    have h0 : (∫ z in Ω, partialDerivNd i Ψ z) = 0 :=
      setIntegral_partialDerivNd_eq_zero i (φ.smooth.mul ψ.smooth) (φ.compactSupport.mul_right)
        ((tsupport_mul_left_subset_nd φ.toFun ψ.toFun).trans φ.tsupport_subset)
    have hdx : partialDerivNd i Ψ = fun z =>
        rawDerivNd (.grad i) φ.toFun z * rawDerivNd .u ψ.toFun z +
          rawDerivNd .u φ.toFun z * rawDerivNd .u (ψ.deriv i).toFun z := by
      funext z
      exact partialDerivNd_mul i (differentiable_of_smooth_nd φ.smooth)
        (differentiable_of_smooth_nd ψ.smooth) z
    have hi1 : Integrable (fun z => rawDerivNd (.grad i) φ.toFun z * rawDerivNd .u ψ.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv (.grad i)).integrable_mul (ψ.memLp_rawDeriv .u)
    have hi2 : Integrable (fun z => rawDerivNd .u φ.toFun z * rawDerivNd .u (ψ.deriv i).toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .u).integrable_mul ((ψ.deriv i).memLp_rawDeriv .u)
    rw [hdx, integral_add hi1 hi2] at h0
    linarith

theorem inner_h2ZeroNd_rawDeriv_zero_of_u_zero {n : ℕ} (Ω : Set (Eucl n)) (u : H2ZeroNd n Ω)
    (hu0 : u.1.ofLp .u = 0) (ψ : SmoothCompactSupportNd n Ω) (β : DerivOrderNd n) :
    ⟪u.1.ofLp β, (smoothJetLpNd n Ω ψ).ofLp .u⟫ = 0 := by
  cases β with
  | u => rw [hu0, inner_zero_left]
  | grad i => rw [inner_h2ZeroNd_grad_smooth, hu0, inner_zero_left, neg_zero]
  | hess i j =>
    revert u
    suffices ∀ u : H2ZeroNd n Ω,
        ⟪u.1.ofLp (.hess i j), (smoothJetLpNd n Ω ψ).ofLp .u⟫ =
          ⟪u.1.ofLp .u, (smoothJetLpNd n Ω ((ψ.deriv i).deriv j)).ofLp .u⟫ by
      intro u hu0; rw [this u, hu0, inner_zero_left]
    apply h2ZeroNd_eq_of_smooth
      (F := fun f => ⟪f.ofLp (.hess i j), (smoothJetLpNd n Ω ψ).ofLp .u⟫)
      (G := fun f => ⟪f.ofLp .u, (smoothJetLpNd n Ω ((ψ.deriv i).deriv j)).ofLp .u⟫)
    · exact continuous_inner.comp ((continuous_ofLp_apply_nd Ω (.hess i j)).prodMk continuous_const)
    · exact continuous_inner.comp ((continuous_ofLp_apply_nd Ω .u).prodMk continuous_const)
    · intro φ
      have h1 := inner_h2ZeroNd_grad_smooth Ω i
        ⟨smoothJetLpNd n Ω (φ.deriv j), smoothJetLpNd_mem_h2ZeroNd n Ω (φ.deriv j)⟩ ψ
      have h2 := inner_h2ZeroNd_grad_smooth Ω j
        ⟨smoothJetLpNd n Ω φ, smoothJetLpNd_mem_h2ZeroNd n Ω φ⟩ (ψ.deriv i)
      have heq1 : (smoothJetLpNd n Ω (φ.deriv j)).ofLp (.grad i) =
          (smoothJetLpNd n Ω φ).ofLp (.hess i j) := rfl
      have heq2 : (smoothJetLpNd n Ω (φ.deriv j)).ofLp .u =
          (smoothJetLpNd n Ω φ).ofLp (.grad j) := rfl
      rw [heq1, heq2, h2, neg_neg] at h1
      exact h1

/-- Any $u \in H^2_0(\Omega)$ whose $L^2(\Omega)$ base component vanishes is identically zero as a
2-jet (`u = 0`). -/
theorem h2ZeroNd_eq_zero_of_u_eq_zero {n : ℕ} (Ω : Set (Eucl n)) {u : H2ZeroNd n Ω}
    (hu0 : u.1.ofLp .u = 0) : u = 0 := by
  have horth : ∀ ψ : SmoothCompactSupportNd n Ω, ⟪u.1, smoothJetLpNd n Ω ψ⟫ = 0 := by
    intro ψ
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro β _
    have hcomp : (smoothJetLpNd n Ω ψ).ofLp β =
        (smoothJetLpNd n Ω (match β with
          | .u => ψ
          | .grad i => ψ.deriv i
          | .hess i j => (ψ.deriv j).deriv i)).ofLp .u := by
      cases β <;> rfl
    rw [hcomp]
    exact inner_h2ZeroNd_rawDeriv_zero_of_u_zero Ω u hu0 _ β
  have hself : ⟪u.1, u.1⟫ = 0 :=
    h2ZeroNd_eq_of_smooth (continuous_const.inner continuous_id) continuous_const horth u
  exact Subtype.ext (inner_self_eq_zero.mp hself)

/-- Poincaré inequality $\|f_u\|_{L^2(\Omega)}^2 \le 4 R^2 \sum_i \|\partial_i f\|^2$ on
$H^2_0(\Omega)$ when $\Omega \subseteq B(0, R)$ and $0 < n$. -/
theorem norm_u_sq_le_grad_sq_nd {n : ℕ} (hn : 0 < n) {Ω : Set (Eucl n)} {R : ℝ} (hR : 0 < R)
    (hΩ : Ω ⊆ Metric.ball (0 : Eucl n) R) :
    ∀ u : H2ZeroNd n Ω, ‖u.1.ofLp .u‖ ^ 2 ≤ 4 * R ^ 2 * bFormJetNd Ω .buckling u.1 u.1 := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    apply h2ZeroNd_le_of_smooth (F := fun f => ‖f.ofLp .u‖ ^ 2)
      (G := fun f => 4 * R ^ 2 * bFormJetNd Ω .buckling f f)
    · exact ((continuous_ofLp_apply_nd Ω .u).norm).pow 2
    · exact continuous_const.mul (continuous_bFormJetNd_diag Ω .buckling)
    · intro φ
      rw [norm_sq_smoothJetNd_apply]
      unfold bFormJetNd
      simp_rw [real_inner_self_eq_norm_sq, norm_sq_smoothJetNd_apply]
      let i0 : Fin (m + 1) := 0
      have htsup_ball : tsupport φ.toFun ⊆ Metric.ball (0 : Eucl (m + 1)) R :=
        φ.tsupport_subset.trans hΩ
      have hvanφ : ∀ (t : ℝ) (y : Fin m → ℝ), R ≤ |t| → φ.toFun (i0.insertNth t y) = 0 := by
        intro t y ht
        apply apply_eq_zero_of_nmem_tsupport
        intro hmem
        have hb := norm_eucl_coord_lt (htsup_ball hmem) i0
        rw [Fin.insertNth_apply_same] at hb
        linarith
      have hvand : ∀ (t : ℝ) (y : Fin m → ℝ), R ≤ |t| →
          partialDerivNd i0 φ.toFun (i0.insertNth t y) = 0 := by
        intro t y ht
        apply apply_eq_zero_of_nmem_tsupport
        intro hmem
        have hb := norm_eucl_coord_lt (htsup_ball (tsupport_partialDerivNd_subset i0 φ.toFun hmem)) i0
        rw [Fin.insertNth_apply_same] at hb
        linarith
      have hsub_u2 : tsupport (fun z => (φ.toFun z) ^ 2) ⊆ tsupport φ.toFun := by
        refine closure_minimal ?_ (isClosed_tsupport _)
        intro z hz; apply subset_tsupport; intro h0; apply hz; simp [h0]
      have hsub_u2' : tsupport (fun z => (φ.toFun z) ^ 2) ⊆ Ω := hsub_u2.trans φ.tsupport_subset
      have hsub_d0 : tsupport (fun z => (partialDerivNd i0 φ.toFun z) ^ 2) ⊆
          tsupport (partialDerivNd i0 φ.toFun) := by
        refine closure_minimal ?_ (isClosed_tsupport _)
        intro z hz; apply subset_tsupport; intro h0; apply hz; simp [h0]
      have hsub_d : tsupport (fun z => (partialDerivNd i0 φ.toFun z) ^ 2) ⊆ Ω :=
        hsub_d0.trans ((tsupport_partialDerivNd_subset i0 φ.toFun).trans φ.tsupport_subset)
      have hsingle : (∫ z in Ω, (rawDerivNd (.grad i0) φ.toFun z) ^ 2) ≤
          ∑ i : Fin (m + 1), ∫ z in Ω, (rawDerivNd (.grad i) φ.toFun z) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin (m + 1) => ∫ z in Ω, (rawDerivNd (.grad i) φ.toFun z) ^ 2)
          (fun i _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ i0)
      suffices hmain : (∫ z in Ω, (φ.toFun z) ^ 2) ≤
          4 * R ^ 2 * ∫ z in Ω, (partialDerivNd i0 φ.toFun z) ^ 2 by
        exact le_trans hmain (mul_le_mul_of_nonneg_left hsingle (by positivity))
      rw [setIntegral_eq_global_of_tsupport_subset_nd hsub_u2',
        setIntegral_eq_global_of_tsupport_subset_nd hsub_d]
      have hint_u : Integrable (fun z : Eucl (m + 1) => (φ.toFun z) ^ 2) volume :=
        (φ.smooth.continuous.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact φ.compactSupport
            ((subset_tsupport _).trans hsub_u2))
      have hint_d : Integrable (fun z : Eucl (m + 1) => (partialDerivNd i0 φ.toFun z) ^ 2) volume :=
        ((contDiff_partialDerivNd i0 φ.smooth).continuous.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_partialDerivNd i0 φ.compactSupport)
            ((subset_tsupport _).trans hsub_d0))
      have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i0).symm
      have hint_u' : Integrable (fun p : ℝ × (Fin m → ℝ) => (φ.toFun (i0.insertNth p.1 p.2)) ^ 2)
          (volume : Measure (ℝ × (Fin m → ℝ))) := by
        rw [Measure.volume_eq_prod]
        exact hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ i0).symm.measurableEmbedding
          |>.mpr hint_u
      have hint_d' : Integrable (fun p : ℝ × (Fin m → ℝ) =>
            (partialDerivNd i0 φ.toFun (i0.insertNth p.1 p.2)) ^ 2)
          (volume : Measure (ℝ × (Fin m → ℝ))) := by
        rw [Measure.volume_eq_prod]
        exact hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ i0).symm.measurableEmbedding
          |>.mpr hint_d
      rw [← MeasurePreserving.integral_comp' hmp (g := fun z => (φ.toFun z) ^ 2),
        ← MeasurePreserving.integral_comp' hmp (g := fun z => (partialDerivNd i0 φ.toFun z) ^ 2)]
      rw [Measure.volume_eq_prod ℝ (Fin m → ℝ)] at hint_u' hint_d' ⊢
      change (∫ p : ℝ × (Fin m → ℝ), φ.toFun (i0.insertNth p.1 p.2) ^ 2 ∂(volume.prod volume)) ≤
        4 * R ^ 2 *
          ∫ p : ℝ × (Fin m → ℝ),
            partialDerivNd i0 φ.toFun (i0.insertNth p.1 p.2) ^ 2 ∂(volume.prod volume)
      rw [integral_prod_symm _ hint_u', integral_prod_symm _ hint_d', ← integral_const_mul]
      apply integral_mono
      · exact hint_u'.swap.integral_prod_left
      · exact (hint_d'.swap.integral_prod_left).const_mul (4 * R ^ 2)
      · intro y
        dsimp only
        rw [integral_real_eq_intervalIntegral_of_vanish (le_of_lt hR)
          (fun t ht => by rw [hvanφ t y ht]; ring),
          integral_real_eq_intervalIntegral_of_vanish (le_of_lt hR)
          (fun t ht => by rw [hvand t y ht]; ring)]
        have hcont_ins : Continuous (fun t : ℝ => i0.insertNth (α := fun _ => ℝ) t y) := by
          rw [continuous_pi_iff]
          intro j
          by_cases hj : j = i0
          · simp only [hj, Fin.insertNth_apply_same]; exact continuous_id
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            simpa [Fin.insertNth_apply_succAbove] using continuous_const
        have hcont_d : Continuous (fun t : ℝ => partialDerivNd i0 φ.toFun (i0.insertNth t y)) :=
          (contDiff_partialDerivNd i0 φ.smooth).continuous.comp hcont_ins
        have hcont_u2 : Continuous (fun t : ℝ => (φ.toFun (i0.insertNth t y)) ^ 2) :=
          (φ.smooth.continuous.comp hcont_ins).pow 2
        set J := ∫ s in (-R)..R, (partialDerivNd i0 φ.toFun (i0.insertNth s y)) ^ 2
        have hJ_nonneg : 0 ≤ J :=
          intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
        have hpt : ∀ t ∈ Set.Icc (-R) R, (φ.toFun (i0.insertNth t y)) ^ 2 ≤ 2 * R * J := by
          intro t ⟨ht1, ht2⟩
          have hderiv : ∀ s ∈ Set.uIcc (-R) t,
              HasDerivAt (fun r => φ.toFun (i0.insertNth r y))
                (partialDerivNd i0 φ.toFun (i0.insertNth s y)) s :=
            fun s _ => hasDerivAt_insertNth i0 (differentiable_of_smooth_nd φ.smooth) s y
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont_d.intervalIntegrable (-R) t)
          have hleft0 : φ.toFun (i0.insertNth (-R) y) = 0 :=
            hvanφ (-R) y (by rw [abs_neg, abs_of_pos hR])
          rw [hleft0, sub_zero] at hftc
          rw [← hftc]
          have hcs := sq_intervalIntegral_le ht1 hcont_d
          have hmono : (∫ s in (-R)..t, (partialDerivNd i0 φ.toFun (i0.insertNth s y)) ^ 2) ≤ J := by
            apply intervalIntegral.integral_mono_interval (le_refl (-R)) ht1 ht2
            · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
            · exact (hcont_d.pow 2).intervalIntegrable (-R) R
          have hsub_nonneg :
              0 ≤ ∫ s in (-R)..t, (partialDerivNd i0 φ.toFun (i0.insertNth s y)) ^ 2 :=
            intervalIntegral.integral_nonneg ht1 (fun _ _ => sq_nonneg _)
          nlinarith
        have hconst_int : (∫ _ in (-R)..R, (2 * R * J)) = 4 * R ^ 2 * J := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [← hconst_int]
        exact intervalIntegral.integral_mono_on (by linarith)
          (hcont_u2.intervalIntegrable (-R) R) intervalIntegrable_const hpt

/-- Green identity $\|\nabla f\|_{L^2(\Omega)}^2 = -\langle f_u, \Delta f\rangle_{L^2(\Omega)}$
on $H^2_0(\Omega)$. -/
theorem grad_eq_neg_inner_u_lap_nd {n : ℕ} (Ω : Set (Eucl n)) :
    ∀ u : H2ZeroNd n Ω,
      bFormJetNd Ω .buckling u.1 u.1 = -⟪u.1.ofLp .u, laplacianJetNd u.1⟫ := by
  apply h2ZeroNd_eq_of_smooth (F := fun f => bFormJetNd Ω .buckling f f)
    (G := fun f => -⟪f.ofLp .u, laplacianJetNd f⟫)
  · exact continuous_bFormJetNd_diag Ω .buckling
  · exact (continuous_inner.comp ((continuous_ofLp_apply_nd Ω .u).prodMk
      (continuous_laplacianJetNd Ω))).neg
  · intro φ
    dsimp only [bFormJetNd, laplacianJetNd]
    rw [inner_sum, ← Finset.sum_neg_distrib]
    congr 1
    funext i
    rw [inner_smoothJetNd_apply, inner_smoothJetNd_apply]
    let Ψ : Eucl n → ℝ := fun z => φ.toFun z * partialDerivNd i φ.toFun z
    have h0 : (∫ z in Ω, partialDerivNd i Ψ z) = 0 :=
      setIntegral_partialDerivNd_eq_zero i (φ.smooth.mul (contDiff_partialDerivNd i φ.smooth))
        (φ.compactSupport.mul_right)
        ((tsupport_mul_left_subset_nd φ.toFun (partialDerivNd i φ.toFun)).trans φ.tsupport_subset)
    have hdx : partialDerivNd i Ψ = fun z =>
        rawDerivNd (.grad i) φ.toFun z * rawDerivNd (.grad i) φ.toFun z +
          rawDerivNd .u φ.toFun z * rawDerivNd (.hess i i) φ.toFun z := by
      funext z
      exact partialDerivNd_mul i (differentiable_of_smooth_nd φ.smooth)
        (differentiable_of_smooth_nd (contDiff_partialDerivNd i φ.smooth)) z
    have hi1 : Integrable (fun z => rawDerivNd (.grad i) φ.toFun z *
        rawDerivNd (.grad i) φ.toFun z) (volume.restrict Ω) :=
      (φ.memLp_rawDeriv (.grad i)).integrable_mul (φ.memLp_rawDeriv (.grad i))
    have hi2 : Integrable (fun z => rawDerivNd .u φ.toFun z *
        rawDerivNd (.hess i i) φ.toFun z) (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .u).integrable_mul (φ.memLp_rawDeriv (.hess i i))
    rw [hdx, integral_add hi1 hi2] at h0
    linarith

/-- Gradient-Laplacian Poincaré bound $\|\nabla f\|_{L^2(\Omega)}^2 \le 4 R^2 a_\Omega(f, f)$ on
$H^2_0(\Omega)$ when $\Omega \subseteq B(0, R)$ and $0 < n$. -/
theorem grad_sq_le_aForm_nd {n : ℕ} (hn : 0 < n) {Ω : Set (Eucl n)} {R : ℝ} (hR : 0 < R)
    (hΩ : Ω ⊆ Metric.ball (0 : Eucl n) R) (u : H2ZeroNd n Ω) :
    bFormJetNd Ω .buckling u.1 u.1 ≤ 4 * R ^ 2 * aFormJetNd Ω u.1 u.1 := by
  have hpoinc := norm_u_sq_le_grad_sq_nd hn hR hΩ u
  have hgreen := grad_eq_neg_inner_u_lap_nd Ω u
  have hb_nonneg : 0 ≤ bFormJetNd Ω .buckling u.1 u.1 := bFormJetNd_self_nonneg Ω .buckling u.1
  have hcs : |⟪u.1.ofLp .u, laplacianJetNd u.1⟫| ≤
      ‖u.1.ofLp .u‖ * ‖laplacianJetNd u.1‖ :=
    abs_real_inner_le_norm _ _
  have hb_le : bFormJetNd Ω .buckling u.1 u.1 ≤
      ‖u.1.ofLp .u‖ * ‖laplacianJetNd u.1‖ := by
    calc bFormJetNd Ω .buckling u.1 u.1
        = |bFormJetNd Ω .buckling u.1 u.1| := (abs_of_nonneg hb_nonneg).symm
      _ = |⟪u.1.ofLp .u, laplacianJetNd u.1⟫| := by rw [hgreen, abs_neg]
      _ ≤ ‖u.1.ofLp .u‖ * ‖laplacianJetNd u.1‖ := hcs
  have hneg_le : -(‖u.1.ofLp .u‖ * ‖laplacianJetNd u.1‖) ≤
      bFormJetNd Ω .buckling u.1 u.1 := by linarith
  have hsq : (bFormJetNd Ω .buckling u.1 u.1) ^ 2 ≤
      ‖u.1.ofLp .u‖ ^ 2 * ‖laplacianJetNd u.1‖ ^ 2 := by
    calc (bFormJetNd Ω .buckling u.1 u.1) ^ 2
        ≤ (‖u.1.ofLp .u‖ * ‖laplacianJetNd u.1‖) ^ 2 := sq_le_sq' hneg_le hb_le
      _ = ‖u.1.ofLp .u‖ ^ 2 * ‖laplacianJetNd u.1‖ ^ 2 := by ring
  have ha_eq : ‖laplacianJetNd u.1‖ ^ 2 = aFormJetNd Ω u.1 u.1 :=
    (real_inner_self_eq_norm_sq _).symm
  rw [ha_eq] at hsq
  have ha_nonneg : 0 ≤ aFormJetNd Ω u.1 u.1 := aFormJetNd_self_nonneg Ω u.1
  have hprod : ‖u.1.ofLp .u‖ ^ 2 * aFormJetNd Ω u.1 u.1 ≤
      (4 * R ^ 2 * bFormJetNd Ω .buckling u.1 u.1) * aFormJetNd Ω u.1 u.1 :=
    mul_le_mul_of_nonneg_right hpoinc ha_nonneg
  by_cases hb0 : bFormJetNd Ω .buckling u.1 u.1 = 0
  · rw [hb0]; positivity
  · have hb_pos : 0 < bFormJetNd Ω .buckling u.1 u.1 := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
    nlinarith

/-- Exact Hessian-Laplacian isometric identity
$\sum_{i,j} \|\partial_i \partial_j f\|^2 = a_\Omega(f, f)$ on $H^2_0(\Omega)$. -/
theorem hessian_eq_aForm_nd {n : ℕ} (Ω : Set (Eucl n)) :
    ∀ u : H2ZeroNd n Ω,
      (∑ i : Fin n, ∑ j : Fin n, ‖u.1.ofLp (.hess i j)‖ ^ 2) = aFormJetNd Ω u.1 u.1 := by
  apply h2ZeroNd_eq_of_smooth
    (F := fun f => ∑ i : Fin n, ∑ j : Fin n, ‖f.ofLp (.hess i j)‖ ^ 2)
    (G := fun f => aFormJetNd Ω f f)
  · exact continuous_finsetSum Finset.univ (fun i _ =>
      continuous_finsetSum Finset.univ (fun j _ =>
        ((continuous_ofLp_apply_nd Ω (.hess i j)).norm).pow 2))
  · exact continuous_aFormJetNd_diag Ω
  · intro φ
    unfold aFormJetNd laplacianJetNd
    rw [sum_inner]
    simp_rw [inner_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [inner_smoothJetNd_apply, norm_sq_smoothJetNd_apply]
    let Ψ1 : Eucl n → ℝ := fun z => partialDerivNd i φ.toFun z * partialDerivNd j (partialDerivNd j φ.toFun) z
    let Ψ2 : Eucl n → ℝ := fun z => partialDerivNd i φ.toFun z * partialDerivNd j (partialDerivNd i φ.toFun) z
    have hfi := contDiff_partialDerivNd i φ.smooth
    have hfj := contDiff_partialDerivNd j φ.smooth
    have hfjj := contDiff_partialDerivNd j hfj
    have hfji := contDiff_partialDerivNd j hfi
    have hfi_comp := hasCompactSupport_partialDerivNd i φ.compactSupport
    have h01 : (∫ z in Ω, partialDerivNd i Ψ1 z) = 0 :=
      setIntegral_partialDerivNd_eq_zero i (hfi.mul hfjj) hfi_comp.mul_right
        ((tsupport_mul_left_subset_nd _ _).trans
          ((tsupport_partialDerivNd_subset i _).trans φ.tsupport_subset))
    have h02 : (∫ z in Ω, partialDerivNd j Ψ2 z) = 0 :=
      setIntegral_partialDerivNd_eq_zero j (hfi.mul hfji) hfi_comp.mul_right
        ((tsupport_mul_left_subset_nd _ _).trans
          ((tsupport_partialDerivNd_subset i _).trans φ.tsupport_subset))
    have hschwarz3 : partialDerivNd i (partialDerivNd j (partialDerivNd j φ.toFun)) =
        partialDerivNd j (partialDerivNd j (partialDerivNd i φ.toFun)) := by
      rw [partialDerivNd_comm i j hfj, partialDerivNd_comm i j φ.smooth]
    have hdiff_eq : (fun z => partialDerivNd i Ψ1 z - partialDerivNd j Ψ2 z) = fun z =>
        rawDerivNd (.hess i i) φ.toFun z * rawDerivNd (.hess j j) φ.toFun z -
          (rawDerivNd (.hess i j) φ.toFun z) ^ 2 := by
      funext z
      dsimp only [Ψ1, Ψ2, rawDerivNd]
      rw [partialDerivNd_mul i (differentiable_of_smooth_nd hfi) (differentiable_of_smooth_nd hfjj) z,
        partialDerivNd_mul j (differentiable_of_smooth_nd hfi) (differentiable_of_smooth_nd hfji) z,
        hschwarz3]
      have hcomm : partialDerivNd i (partialDerivNd j φ.toFun) z =
          partialDerivNd j (partialDerivNd i φ.toFun) z := by
        rw [partialDerivNd_comm i j φ.smooth]
      rw [hcomm]
      ring
    have hi1 : Integrable (partialDerivNd i Ψ1) (volume.restrict Ω) :=
      ((contDiff_partialDerivNd i (hfi.mul hfjj)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_partialDerivNd i hfi_comp.mul_right)).restrict
    have hi2 : Integrable (partialDerivNd j Ψ2) (volume.restrict Ω) :=
      ((contDiff_partialDerivNd j (hfi.mul hfji)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_partialDerivNd j hfi_comp.mul_right)).restrict
    have hi_prod : Integrable (fun z => rawDerivNd (.hess i i) φ.toFun z *
        rawDerivNd (.hess j j) φ.toFun z) (volume.restrict Ω) :=
      (φ.memLp_rawDeriv (.hess i i)).integrable_mul (φ.memLp_rawDeriv (.hess j j))
    have hi_sq : Integrable (fun z => (rawDerivNd (.hess i j) φ.toFun z) ^ 2)
        (volume.restrict Ω) := by
      have h := (φ.memLp_rawDeriv (.hess i j)).integrable_mul (φ.memLp_rawDeriv (.hess i j))
      convert h using 1
      funext z; dsimp only [Pi.mul_apply]; ring
    have hsub0 : (∫ z in Ω, (partialDerivNd i Ψ1 z - partialDerivNd j Ψ2 z)) = 0 := by
      rw [integral_sub hi1 hi2, h01, h02, sub_self]
    rw [hdiff_eq, integral_sub hi_prod hi_sq] at hsub0
    linarith

/-- Full $H^2(\Omega)$-norm control by $a_\Omega(u, u)$ on bounded domains ($0 < n$):
$\|u\|_{\mathrm{JetL2Nd}}^2 \le (1 + 4 R^2 + 16 R^4) a_\Omega(u, u)$. -/
theorem jetL2Nd_norm_sq_le_aForm {n : ℕ} (hn : 0 < n) {Ω : Set (Eucl n)} {R : ℝ} (hR : 0 < R)
    (hΩ : Ω ⊆ Metric.ball (0 : Eucl n) R) (u : H2ZeroNd n Ω) :
    ‖u.1‖ ^ 2 ≤ (1 + 4 * R ^ 2 + 16 * R ^ 4) * aFormJetNd Ω u.1 u.1 := by
  rw [PiLp.norm_sq_eq_of_L2, sum_derivOrderNd]
  have hu_le := norm_u_sq_le_grad_sq_nd hn hR hΩ u
  have hgrad_le := grad_sq_le_aForm_nd hn hR hΩ u
  have hhess := hessian_eq_aForm_nd Ω u
  have hgrad_def : (∑ i : Fin n, ‖u.1.ofLp (.grad i)‖ ^ 2) = bFormJetNd Ω .buckling u.1 u.1 := by
    unfold bFormJetNd
    simp_rw [real_inner_self_eq_norm_sq]
  have hu_a : ‖u.1.ofLp .u‖ ^ 2 ≤ 16 * R ^ 4 * aFormJetNd Ω u.1 u.1 := by
    calc ‖u.1.ofLp .u‖ ^ 2
        ≤ 4 * R ^ 2 * bFormJetNd Ω .buckling u.1 u.1 := hu_le
      _ ≤ 4 * R ^ 2 * (4 * R ^ 2 * aFormJetNd Ω u.1 u.1) :=
          mul_le_mul_of_nonneg_left hgrad_le (by positivity)
      _ = 16 * R ^ 4 * aFormJetNd Ω u.1 u.1 := by ring
  linarith

theorem aFormH2Nd_pos_of_ne_zero {n : ℕ} (hn : 0 < n) {Ω : Set (Eucl n)}
    (hΩ : Bornology.IsBounded Ω) {u : H2ZeroNd n Ω} (hu : u ≠ 0) :
    0 < aFormH2Nd Ω u u := by
  obtain ⟨R, hR, hball⟩ := hΩ.subset_ball_lt 0 (0 : Eucl n)
  have hnonneg : 0 ≤ aFormH2Nd Ω u u := aFormJetNd_self_nonneg Ω u.1
  refine lt_of_le_of_ne hnonneg (fun h0 => hu ?_)
  have hnorm_le := jetL2Nd_norm_sq_le_aForm hn hR hball u
  change ‖u.1‖ ^ 2 ≤ (1 + 4 * R ^ 2 + 16 * R ^ 4) * aFormH2Nd Ω u u at hnorm_le
  rw [← h0, mul_zero] at hnorm_le
  have hnorm0 : ‖u.1‖ = 0 := by nlinarith [norm_nonneg u.1]
  exact Subtype.ext (norm_eq_zero.mp hnorm0)

theorem bFormH2Nd_pos_of_ne_zero {n : ℕ} (hn : 0 < n) {Ω : Set (Eucl n)}
    (hΩ : Bornology.IsBounded Ω) (kind : ProblemKind) {u : H2ZeroNd n Ω} (hu : u ≠ 0) :
    0 < bFormH2Nd Ω kind u u := by
  obtain ⟨R, hR, hball⟩ := hΩ.subset_ball_lt 0 (0 : Eucl n)
  have hnonneg : 0 ≤ bFormH2Nd Ω kind u u := bFormJetNd_self_nonneg Ω kind u.1
  refine lt_of_le_of_ne hnonneg (fun h0 => hu ?_)
  cases kind with
  | buckling =>
    have hu_le := norm_u_sq_le_grad_sq_nd hn hR hball u
    change ‖u.1.ofLp .u‖ ^ 2 ≤ 4 * R ^ 2 * bFormH2Nd Ω .buckling u u at hu_le
    rw [← h0, mul_zero] at hu_le
    have hu0 : u.1.ofLp .u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u.1.ofLp .u)])
    exact h2ZeroNd_eq_zero_of_u_eq_zero Ω hu0
  | plate =>
    have hnorm0 : ‖u.1.ofLp .u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact h0.symm
    have hu0 : u.1.ofLp .u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u.1.ofLp .u)])
    exact h2ZeroNd_eq_zero_of_u_eq_zero Ω hu0

/-! ### Bounded continuous multipliers `mulContLpNd` on $L^2(\Omega)$ for bounded $\Omega$ -/

theorem exists_nonneg_bound_on_bounded_nd {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {w : Eucl n → ℝ} (hw : Continuous w) :
    ∃ (R C : ℝ), 0 ≤ C ∧ Ω ⊆ Metric.closedBall (0 : Eucl n) R ∧
      ∀ z ∈ Metric.closedBall (0 : Eucl n) R, ‖w z‖ ≤ C := by
  obtain ⟨R, hR, hball⟩ := hΩ.subset_ball_lt 0 (0 : Eucl n)
  have hsub : Ω ⊆ Metric.closedBall (0 : Eucl n) R := hball.trans Metric.ball_subset_closedBall
  have hcomp : IsCompact (Metric.closedBall (0 : Eucl n) R) :=
    ProperSpace.isCompact_closedBall (0 : Eucl n) R
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨R, max 0 C0, le_max_left 0 C0, hsub, fun z hz => ?_⟩
  exact le_trans (hC0 z hz) (le_max_right 0 C0)

theorem ae_mem_closedBall_of_subset_nd {n : ℕ} {Ω : Set (Eucl n)} {R : ℝ}
    (hsub : Ω ⊆ Metric.closedBall (0 : Eucl n) R) :
    ∀ᵐ z ∂(volume.restrict Ω), z ∈ Metric.closedBall (0 : Eucl n) R := by
  have hm : MeasurableSet (Metric.closedBall (0 : Eucl n) R)ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  rw [Filter.Eventually, mem_ae_iff]
  change (volume.restrict Ω) (Metric.closedBall (0 : Eucl n) R)ᶜ = 0
  rw [Measure.restrict_apply hm]
  suffices (Metric.closedBall (0 : Eucl n) R)ᶜ ∩ Ω = ∅ by simp [this]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hnot hz
  exact hnot (hsub hz)

theorem memLp_mul_of_bounded_nd {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {w : Eucl n → ℝ} (hw : Continuous w) (f : Lp ℝ 2 (volume.restrict Ω)) :
    MemLp (fun z => w z * (f : Eucl n → ℝ) z) 2 (volume.restrict Ω) := by
  obtain ⟨R, C, _, hsub, hC⟩ := exists_nonneg_bound_on_bounded_nd hΩ hw
  have h_ae : ∀ᵐ z ∂(volume.restrict Ω),
      ‖w z * (f : Eucl n → ℝ) z‖ ≤ C * ‖(f : Eucl n → ℝ) z‖ := by
    filter_upwards [ae_mem_closedBall_of_subset_nd hsub] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun z => w z * (f : Eucl n → ℝ) z) (volume.restrict Ω) :=
    show AEStronglyMeasurable (w * (f : Eucl n → ℝ)) (volume.restrict Ω) from
      hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  exact MemLp.mono' ((Lp.memLp f).norm.const_mul C) hmeas h_ae

/-- Continuous linear multiplication operator $f \mapsto w \cdot f$ on $L^2(\Omega)$ for any
bounded $\Omega \subseteq \mathbb{R}^n$ and continuous $w : \mathbb{R}^n \to \mathbb{R}$. -/
noncomputable def mulContLpNd {n : ℕ} (Ω : Set (Eucl n)) (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : Continuous w) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_bounded_nd hΩ hw f).toLp (fun z => w z * (f : Eucl n → ℝ) z)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add f g] with z hz
        simp only [hz, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c f] with z hz
        simp only [hz, Pi.smul_apply, smul_eq_mul]
        ring }
    (Classical.choose (Classical.choose_spec (exists_nonneg_bound_on_bounded_nd hΩ hw)))
    (fun f => by
      let R := Classical.choose (exists_nonneg_bound_on_bounded_nd hΩ hw)
      have hspec := Classical.choose_spec (exists_nonneg_bound_on_bounded_nd hΩ hw)
      let C := Classical.choose hspec
      obtain ⟨hC0, hsub, hC⟩ := Classical.choose_spec hspec
      let tf : Lp ℝ 2 (volume.restrict Ω) :=
        (memLp_mul_of_bounded_nd hΩ hw f).toLp (fun z => w z * (f : Eucl n → ℝ) z)
      change ‖tf‖ ≤ C * ‖f‖
      have h_ae : ∀ᵐ z ∂(volume.restrict Ω),
          ‖(tf : Eucl n → ℝ) z‖ ≤ ‖(C • (f : Eucl n → ℝ)) z‖ := by
        filter_upwards [(memLp_mul_of_bounded_nd hΩ hw f).coeFn_toLp,
          ae_mem_closedBall_of_subset_nd hsub] with z hcoe hz
        rw [hcoe, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
          show ‖C‖ = C from Real.norm_of_nonneg hC0]
        exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
      have hel : eLpNorm (tf : Eucl n → ℝ) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (f : Eucl n → ℝ) 2 (volume.restrict Ω) := by
        calc eLpNorm (tf : Eucl n → ℝ) 2 (volume.restrict Ω)
            ≤ eLpNorm (C • (f : Eucl n → ℝ)) 2 (volume.restrict Ω) :=
              eLpNorm_mono_ae (Lp.aestronglyMeasurable tf) h_ae
          _ = ENNReal.ofReal C * eLpNorm (f : Eucl n → ℝ) 2 (volume.restrict Ω) := by
              rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hC0]
      rw [Lp.norm_def, Lp.norm_def]
      have hfin : ENNReal.ofReal C * eLpNorm (f : Eucl n → ℝ) 2 (volume.restrict Ω) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
      have htr := (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top tf) hfin).mpr hel
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr
      exact htr)

theorem mulContLpNd_coeFn {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {w : Eucl n → ℝ} (hw : Continuous w) (f : Lp ℝ 2 (volume.restrict Ω)) :
    (mulContLpNd Ω hΩ w hw f : Eucl n → ℝ) =ᵐ[volume.restrict Ω]
      fun z => w z * (f : Eucl n → ℝ) z :=
  (memLp_mul_of_bounded_nd hΩ hw f).coeFn_toLp

theorem mulContLpNd_toLp {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {w : Eucl n → ℝ} (hw : Continuous w) {f : Eucl n → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hwf : MemLp (fun z => w z * f z) 2 (volume.restrict Ω)) :
    mulContLpNd Ω hΩ w hw (hf.toLp f) = hwf.toLp (fun z => w z * f z) := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLpNd_coeFn hΩ hw (hf.toLp f), hf.coeFn_toLp, hwf.coeFn_toLp]
    with z h1 h2 h3
  rw [h1, h2, h3]

end TruthMines.BucklingPlateRatio
