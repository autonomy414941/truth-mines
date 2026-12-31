/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support
public import TruthMines.Core.Topology.BrouwerDegree.PiolaDivergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import TruthMines.Core.Analysis.ParametricIntervalIntegral

/-!
# Smooth Divergence Surjectivity on Open Boxes and Open Balls

This module proves that on any open box or open ball in `EuclideanSpace ℝ (Fin n)`, every smooth
compactly supported scalar function `φ` with `∫ x, φ x = 0` is the divergence of a smooth
compactly supported vector field `v` supported in the same box or ball (Fonseca–Gangbo Ch. 1;
Deimling Ch. 1; Outerelo–Ruiz Ch. IV §1):

1. `contDiff_parametric_intervalIntegral_right`: smoothness (`C^∞`) of variable-upper-limit
   parametric interval integrals (via `TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim`).
2. `exists_divergence_eq_on_box`: inductive proof on open coordinate boxes `openBox a b`.
3. `exists_divergence_eq_on_ball`: extension to any open ball `Metric.ball c r` via a finite
   smooth partition of unity on `tsupport φ` and straight-line chains of overlapping cubes.
-/

set_option autoImplicit false

open Bornology MeasureTheory Metric Set
open scoped Classical _root_.Topology Interval

@[expose] public section

namespace TruthMines.Core.Topology.BrouwerDegree

/-- The open coordinate box `{x | ∀ i, x i ∈ Ioo (a i) (b i)}` in `EuclideanSpace ℝ (Fin n)`. -/
def openBox {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Ioo (a i) (b i)}

private lemma isOpen_openBox {n : ℕ} (a b : Fin n → ℝ) : IsOpen (openBox a b) := by
  have heq : openBox a b = ⋂ i : Fin n,
      (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' Ioo (a i) (b i) := by
    ext x; simp [openBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- The open coordinate cube `{x | ∀ i, x i ∈ Ioo (p i - s) (p i + s)}` centered at `p`. -/
private def openCube {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  openBox (fun i => p i - s) (fun i => p i + s)

private lemma norm_le_sum_abs_coord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ i : Fin n, |x i| := by
  have hrep : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    change x j = (EuclideanSpace.proj j) (∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ))
    rw [map_sum]
    simp [EuclideanSpace.single]
  calc ‖x‖ = ‖∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← hrep]
    _ ≤ ∑ i : Fin n, ‖x i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |x i| := by
      apply Finset.sum_congr rfl
      intro i _
      have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [EuclideanSpace.single]
      rw [norm_smul, Real.norm_eq_abs, hsingle, mul_one]

private lemma openCube_subset_ball {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    openCube p s ⊆ Metric.ball p (((n : ℝ) + 1) * s) := by
  intro x hx
  rw [mem_ball, dist_eq_norm]
  have h1 : ‖x - p‖ ≤ ∑ i : Fin n, |(x - p) i| := norm_le_sum_abs_coord (x - p)
  have h2 : ∑ i : Fin n, |(x - p) i| ≤ ∑ _i : Fin n, s := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hx i
    rw [PiLp.sub_apply]
    exact (abs_lt.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩).le
  have h3 : ∑ _i : Fin n, s = (n : ℝ) * s := by simp
  linarith

private lemma closedBall_subset_openCube {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hrs : r < s) :
    Metric.closedBall p r ⊆ openCube p s := by
  intro x hx i
  have hdist : ‖x - p‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hcoord : |x i - p i| ≤ r := by
    calc |x i - p i| = ‖(x - p) i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) i
      _ ≤ r := hdist
  exact ⟨by linarith [(abs_le.mp hcoord).1], by linarith [(abs_le.mp hcoord).2]⟩

/-! ### Smoothness of Parametric Interval Integrals -/

/-- A variable-upper-limit parametric interval integral `(x, s) ↦ ∫ t in a..s, g (x, t)` of a
smooth (`C^∞`) function is smooth (`C^∞`), proved via the linear substitution `t = (s - a) * u + a`
and `TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim`. -/
private lemma contDiff_parametric_intervalIntegral_right
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) {g : E × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ => ∫ t in a..p.2, g (p.1, t)) := by
  have heq : (fun p : E × ℝ => ∫ t in a..p.2, g (p.1, t)) =
      fun p : E × ℝ => (p.2 - a) * ∫ u in (0 : ℝ)..1, g (p.1, (p.2 - a) * u + a) := by
    ext ⟨x, s⟩
    have hsub := intervalIntegral.smul_integral_comp_mul_add (f := fun t => g (x, t))
      (c := s - a) (d := a) (a := (0 : ℝ)) (b := 1)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
    exact hsub.symm
  rw [heq]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ => p.2 - a) :=
    contDiff_snd.sub contDiff_const
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun q : (E × ℝ) × ℝ => g (q.1.1, (q.1.2 - a) * q.2 + a)) := by
    refine hg.comp ?_
    refine ContDiff.prodMk (contDiff_fst.comp contDiff_fst) ?_
    exact (((contDiff_snd.comp contDiff_fst).sub contDiff_const).mul contDiff_snd).add contDiff_const
  exact h1.mul (contDiffOn_univ.mp
    (TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim
      (U := Set.univ) isOpen_univ (zero_le_one (α := ℝ)) zero_lt_one hinner.contDiffOn))

/-! ### Directional Derivative & Dimension-Splitting Helpers -/

/-- The Fréchet derivative of `g` at `x` applied to `u` equals the 1D derivative of
`h ↦ g (x + h • u)` at `0`. -/
private lemma fderiv_apply_eq_of_hasDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x u : E} {d : F}
    (hg : DifferentiableAt ℝ g x)
    (hd : HasDerivAt (fun h : ℝ => g (x + h • u)) d 0) :
    fderiv ℝ g x u = d := by
  have hline : HasDerivAt (fun h : ℝ => x + h • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • u) := by
    simpa using hg.hasFDerivAt
  have hcomp : HasDerivAt (fun h : ℝ => g (x + h • u)) (fderiv ℝ g x u) 0 :=
    hg'.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.unique hd

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin (n + 1))` into its `0`-th
coordinate and its tail `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def splitFirstEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  ({ toFun := fun x => (x 0, WithLp.toLp 2 (fun i : Fin n => x i.succ))
     invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
     map_add' := fun x y => by ext <;> rfl
     map_smul' := fun c x => by ext <;> rfl
     left_inv := fun x => by
       ext i
       cases i using Fin.cases with
       | zero => rfl
       | succ j => rfl
     right_inv := fun p => by
       ext
       · rfl
       · rfl } : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n)).toContinuousLinearEquiv

private lemma splitFirstEquiv_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    splitFirstEquiv n x = (x 0, WithLp.toLp 2 (fun i : Fin n => x i.succ)) := rfl

private lemma splitFirstEquiv_symm_apply_zero (n : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (splitFirstEquiv n).symm (t, y) 0 = t := rfl

private lemma splitFirstEquiv_symm_apply_succ (n : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (splitFirstEquiv n).symm (t, y) i.succ = y i := rfl

private lemma volume_preserving_splitFirstEquiv_symm (n : ℕ) :
    MeasurePreserving (splitFirstEquiv n).symm (volume.prod volume) volume := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (@WithLp.ofLp 2 (Fin n → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin n))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have h3 : MeasurePreserving (@WithLp.toLp 2 (Fin (n + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (n + 1))
  have hcomp := (h3.comp h2).comp h1
  convert hcomp using 1
  ext ⟨t, y⟩ i
  cases i using Fin.cases with
  | zero =>
    simp [splitFirstEquiv_symm_apply_zero, MeasurableEquiv.piFinSuccAbove]
  | succ j =>
    simp [splitFirstEquiv_symm_apply_succ, MeasurableEquiv.piFinSuccAbove]

/-- A compact subset of an open box `openBox a b` fits inside a strictly smaller closed box. -/
private lemma exists_closed_subbox_of_compact {n : ℕ} {a b : Fin n → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_sub : K ⊆ openBox a b)
    (hab : ∀ i, a i < b i) :
    ∃ (a' b' : Fin n → ℝ), (∀ i, a i < a' i ∧ a' i < b' i ∧ b' i < b i) ∧
      K ⊆ {x | ∀ i, x i ∈ Icc (a' i) (b' i)} := by
  have hcoord : ∀ i : Fin n, ∃ ai bi : ℝ, a i < ai ∧ ai < bi ∧ bi < b i ∧
      ∀ x ∈ K, x i ∈ Icc ai bi := by
    intro i
    by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => x i) K :=
        (EuclideanSpace.proj i).continuous.continuousOn
      obtain ⟨xmin, hxminK, hmin⟩ := hK_comp.exists_isMinOn hKne hcont
      obtain ⟨xmax, hxmaxK, hmax⟩ := hK_comp.exists_isMaxOn hKne hcont
      have hmin_gt : a i < xmin i := (hK_sub hxminK i).1
      have hmax_lt : xmax i < b i := (hK_sub hxmaxK i).2
      have hmin_le_max : xmin i ≤ xmax i := hmin hxmaxK
      refine ⟨(a i + xmin i) / 2, (xmax i + b i) / 2, by linarith, by linarith, by linarith,
        fun x hx => ?_⟩
      have hx_ge : xmin i ≤ x i := hmin hx
      have hx_le : x i ≤ xmax i := hmax hx
      exact ⟨by linarith, by linarith⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      refine ⟨a i + (b i - a i) / 3, b i - (b i - a i) / 3,
        by linarith [hab i], by linarith [hab i], by linarith [hab i],
        fun _ h => absurd h (notMem_empty _)⟩
  choose a' b' ha' hb' hlt' hmem' using hcoord
  exact ⟨a', b', fun i => ⟨ha' i, hb' i, hlt' i⟩, fun x hx i => hmem' i x hx⟩

/-! ### Box Divergence Surjectivity -/

/-- **Box Divergence Surjectivity** (Fonseca–Gangbo Ch. 1; Outerelo–Ruiz Ch. IV §1):
On any nonempty open box `openBox a b ⊂ ℝⁿ`, every smooth function `φ` with
`tsupport φ ⊆ openBox a b` and `∫ x, φ x = 0` is the divergence of a smooth vector field `v`
with `tsupport v ⊆ openBox a b`. -/
theorem exists_divergence_eq_on_box :
    ∀ {n : ℕ} {a b : Fin n → ℝ}, (∀ i, a i < b i) →
      ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ (⊤ : ℕ∞) φ →
        tsupport φ ⊆ openBox a b →
        ∫ x, φ x = 0 →
        ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiff ℝ (⊤ : ℕ∞) v ∧ tsupport v ⊆ openBox a b ∧ ∀ x, divergence v x = φ x := by
  intro n
  induction n with
  | zero =>
    intro a b _ φ _ _ hφ_int
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 := by
      have h1 := PiLp.volume_preserving_toLp (Fin 0)
      rw [← h1.map_eq]
      have hpi : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
        ext s hs
        by_cases h0 : (0 : Fin 0 → ℝ) ∈ s
        · have hs_univ : s = Set.univ := by
            ext x; exact ⟨fun _ => mem_univ _, fun _ => Subsingleton.elim (0 : Fin 0 → ℝ) x ▸ h0⟩
          rw [hs_univ, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (mem_univ _)]
          change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
          rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by simp, Measure.pi_pi]
          simp
        · have hs_emp : s = ∅ := by
            ext x; simp only [mem_empty_iff_false, iff_false]
            intro hx; exact h0 (Subsingleton.elim x 0 ▸ hx)
          rw [hs_emp, measure_empty, measure_empty]
      rw [hpi, Measure.map_dirac' h1.measurable]
      rfl
    have hφ0 : φ 0 = 0 := by
      simpa [hvol] using hφ_int
    refine ⟨0, contDiff_const, by simp, fun x => ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, divergence_zero, hφ0]
  | succ n ih =>
    intro a b hab φ hφ_cd hφ_supp hφ_int
    let e := splitFirstEquiv n
    let a' : Fin n → ℝ := fun i => a i.succ
    let b' : Fin n → ℝ := fun i => b i.succ
    have hab' : ∀ i, a' i < b' i := fun i => hab i.succ
    have hφ_comp : HasCompactSupport φ := by
      have hbdd : IsBounded (openBox a b) := by
        obtain ⟨R, hR_pos, hR⟩ : ∃ R > 0, ∀ i, |a i| ≤ R ∧ |b i| ≤ R := by
          let M := Finset.univ.sup' Finset.univ_nonempty (fun i => max |a i| |b i|)
          refine ⟨M + 1, by
            have h0 : 0 ≤ M := le_trans (abs_nonneg _) ((le_max_left _ _).trans
              (Finset.le_sup' (fun i => max |a i| |b i|) (Finset.mem_univ (0 : Fin (n + 1)))))
            linarith, fun i => ?_⟩
          have hi : max |a i| |b i| ≤ M :=
            Finset.le_sup' (fun i => max |a i| |b i|) (Finset.mem_univ i)
          exact ⟨(le_max_left _ _).trans (by linarith), (le_max_right _ _).trans (by linarith)⟩
        rw [isBounded_iff_subset_closedBall 0]
        refine ⟨((n + 1 : ℕ) : ℝ) * R, fun x hx => ?_⟩
        rw [mem_closedBall, dist_zero_right]
        refine (norm_le_sum_abs_coord x).trans ?_
        have hsum : ∑ i : Fin (n + 1), |x i| ≤ ∑ _i : Fin (n + 1), R := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := hx i
          have hRi := hR i
          rw [abs_le]
          exact ⟨by linarith [(abs_le.mp hRi.1).1, hi.1],
            by linarith [(abs_le.mp hRi.2).2, hi.2]⟩
        simpa using hsum
      exact (hbdd.subset hφ_supp).isCompact_closure.of_isClosed_subset
        (isClosed_tsupport φ) subset_closure
    obtain ⟨a₁, b₁, hab₁, hsupp_sub₁⟩ :=
      exists_closed_subbox_of_compact hφ_comp hφ_supp hab
    let φ_slice : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => φ (e.symm (p.2, p.1))
    have hφ_slice_cd : ContDiff ℝ (⊤ : ℕ∞) φ_slice :=
      hφ_cd.comp (e.symm.contDiff.comp (contDiff_snd.prodMk contDiff_fst))
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ∫ t in (a 0)..(b 0), φ_slice (y, t)
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      contDiffOn_univ.mp
        (TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim
          (U := Set.univ) isOpen_univ (hab 0).le zero_lt_one hφ_slice_cd.contDiffOn)
    have hφ_slice_zero_t : ∀ y t, t ∉ Icc (a₁ 0) (b₁ 0) → φ_slice (y, t) = 0 := by
      intro y t ht
      dsimp only [φ_slice]
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hcoord := hsupp_sub₁ hmem 0
      rw [splitFirstEquiv_symm_apply_zero] at hcoord
      exact ht hcoord
    have hφ_slice_zero_y : ∀ y t,
        (∃ i : Fin n, y i ∉ Icc (a₁ i.succ) (b₁ i.succ)) → φ_slice (y, t) = 0 := by
      intro y t ⟨i, hi⟩
      dsimp only [φ_slice]
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hcoord := hsupp_sub₁ hmem i.succ
      rw [splitFirstEquiv_symm_apply_succ] at hcoord
      exact hi hcoord
    have hψ_eq_full : ∀ y, ψ y = ∫ t : ℝ, φ_slice (y, t) := by
      intro y
      dsimp only [ψ]
      rw [intervalIntegral.integral_of_le (hab 0).le]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
        hφ_slice_zero_t y t fun hcc => ht ?_
      exact ⟨lt_of_lt_of_le (hab₁ 0).1 hcc.1, le_trans hcc.2 (hab₁ 0).2.2.le⟩
    have hψ_supp : tsupport ψ ⊆ openBox a' b' := by
      have hcl : IsClosed {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Icc (a₁ i.succ) (b₁ i.succ)} := by
        have heq : {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Icc (a₁ i.succ) (b₁ i.succ)} =
            ⋂ i : Fin n,
              (fun y : EuclideanSpace ℝ (Fin n) => y i) ⁻¹' Icc (a₁ i.succ) (b₁ i.succ) := by
          ext y; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
      have hsub : Function.support ψ ⊆ {y | ∀ i, y i ∈ Icc (a₁ i.succ) (b₁ i.succ)} := by
        intro y hy
        by_contra hnot
        simp only [mem_ofPred_eq, not_forall] at hnot
        have hψ0 : ψ y = 0 := by
          dsimp only [ψ]
          simp [hφ_slice_zero_y y _ hnot]
        exact hy hψ0
      refine (closure_minimal hsub hcl).trans fun y hy i => ?_
      have hi := hy i
      exact ⟨lt_of_lt_of_le (hab₁ i.succ).1 hi.1, lt_of_le_of_lt hi.2 (hab₁ i.succ).2.2⟩
    have hψ_int : ∫ y, ψ y = 0 := by
      have hφ_int_able : Integrable φ volume :=
        hφ_cd.continuous.integrable_of_hasCompactSupport hφ_comp
      have hpull_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => φ (e.symm p))
          (volume.prod volume) :=
        ((volume_preserving_splitFirstEquiv_symm n).integrable_comp_emb
          e.symm.toHomeomorph.measurableEmbedding).mpr hφ_int_able
      have hpull_eq : ∫ p : ℝ × EuclideanSpace ℝ (Fin n), φ (e.symm p) ∂(volume.prod volume) =
          ∫ x, φ x :=
        (volume_preserving_splitFirstEquiv_symm n).integral_comp
          e.symm.toHomeomorph.measurableEmbedding φ
      calc ∫ y, ψ y = ∫ y, ∫ t, φ (e.symm (t, y)) := by simp_rw [hψ_eq_full]; rfl
        _ = ∫ p : ℝ × EuclideanSpace ℝ (Fin n), φ (e.symm p) ∂(volume.prod volume) :=
            (integral_prod_symm _ hpull_int).symm
        _ = ∫ x, φ x := hpull_eq
        _ = 0 := hφ_int
    obtain ⟨w, hw_cd, hw_supp, hw_div⟩ := ih hab' hψ_cd hψ_supp hψ_int
    let c₀ : ℝ := (a 0 + b 0) / 2
    let r₀ : ℝ := (b 0 - a 0) / 3
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [hab 0]
    let bump : ContDiffBump c₀ := ⟨r₀ / 2, r₀, half_pos hr₀_pos, half_lt_self hr₀_pos⟩
    let η : ℝ → ℝ := bump.normed volume
    have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := bump.contDiff_normed
    have hη_int : ∫ t, η t = 1 := bump.integral_normed
    have hη_tsupp : tsupport η = Metric.closedBall c₀ r₀ := bump.tsupport_normed_eq
    have hη_sub : tsupport η ⊆ Ioo (a 0) (b 0) := by
      rw [hη_tsupp]
      intro t ht
      have hd : |t - c₀| ≤ r₀ := by simpa [mem_closedBall, Real.dist_eq] using ht
      have h1 := (abs_le.mp hd).1
      have h2 := (abs_le.mp hd).2
      dsimp [c₀, r₀] at h1 h2
      exact ⟨by linarith [hab 0], by linarith [hab 0]⟩
    let g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => φ_slice p - η p.2 * ψ p.1
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      hφ_slice_cd.sub ((hη_cd.comp contDiff_snd).mul (hψ_cd.comp contDiff_fst))
    let v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x =>
      e.symm (∫ t in (a 0)..(x 0), g ((e x).2, t), η (x 0) • w ((e x).2))
    have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := by
      refine e.symm.contDiff.comp (ContDiff.prodMk ?_ ?_)
      · have h1 := contDiff_parametric_intervalIntegral_right (a 0) hg_cd
        have harg : ContDiff ℝ (⊤ : ℕ∞)
            (fun x : EuclideanSpace ℝ (Fin (n + 1)) => ((e x).2, x 0)) :=
          (contDiff_snd.comp e.contDiff).prodMk (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff
        exact h1.comp harg
      · exact (hη_cd.comp (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff).smul
          (hw_cd.comp (contDiff_snd.comp e.contDiff))
    have hv_supp : tsupport v ⊆ openBox a b := by
      have hw_comp : HasCompactSupport w := by
        have hbdd : IsBounded (openBox a' b') := by
          by_cases hn : 0 < n
          · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
            let M := Finset.univ.sup' Finset.univ_nonempty (fun i => max |a' i| |b' i|)
            have hM0 : 0 ≤ M := le_trans (abs_nonneg _) ((le_max_left _ _).trans
              (Finset.le_sup' (fun i => max |a' i| |b' i|) (Finset.mem_univ ⟨0, hn⟩)))
            rw [isBounded_iff_subset_closedBall 0]
            refine ⟨(n : ℝ) * (M + 1), fun y hy => ?_⟩
            rw [mem_closedBall, dist_zero_right]
            refine (norm_le_sum_abs_coord y).trans ?_
            have hsum : ∑ i : Fin n, |y i| ≤ ∑ _i : Fin n, (M + 1) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi := hy i
              have hMi : max |a' i| |b' i| ≤ M :=
                Finset.le_sup' (fun i => max |a' i| |b' i|) (Finset.mem_univ i)
              rw [abs_le]
              exact ⟨by linarith [(abs_le.mp ((le_max_left _ _).trans hMi)).1, hi.1],
                by linarith [(abs_le.mp ((le_max_right _ _).trans hMi)).2, hi.2]⟩
            have hconst : ∑ _i : Fin n, (M + 1) = (n : ℝ) * (M + 1) := by simp; ring
            linarith
          · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
            subst hn0
            exact (Set.toFinite _).isBounded
        exact (hbdd.subset hw_supp).isCompact_closure.of_isClosed_subset
          (isClosed_tsupport w) subset_closure
      obtain ⟨aw, bw, habw, hsupp_w⟩ := exists_closed_subbox_of_compact hw_comp hw_supp hab'
      let a0' : ℝ := min (a₁ 0) (c₀ - r₀)
      let b0' : ℝ := max (b₁ 0) (c₀ + r₀)
      have ha0' : a 0 < a0' := lt_min (hab₁ 0).1 (by dsimp [c₀, r₀]; linarith [hab 0])
      have hb0' : b0' < b 0 := max_lt (hab₁ 0).2.2 (by dsimp [c₀, r₀]; linarith [hab 0])
      let aC : Fin (n + 1) → ℝ := Fin.cons a0' (fun i => min (a₁ i.succ) (aw i))
      let bC : Fin (n + 1) → ℝ := Fin.cons b0' (fun i => max (b₁ i.succ) (bw i))
      let C : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | ∀ i, x i ∈ Icc (aC i) (bC i)}
      have hC_closed : IsClosed C := by
        have heq : C = ⋂ i : Fin (n + 1),
            (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x i) ⁻¹' Icc (aC i) (bC i) := by
          ext x; simp [C]
        rw [heq]
        exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
      have hC_sub : C ⊆ openBox a b := by
        intro x hx i
        cases i using Fin.cases with
        | zero =>
          have h0 := hx 0
          exact ⟨lt_of_lt_of_le ha0' h0.1, lt_of_le_of_lt h0.2 hb0'⟩
        | succ j =>
          have hj := hx j.succ
          simp only [aC, bC, Fin.cons_succ] at hj
          exact ⟨lt_of_lt_of_le (lt_min (hab₁ j.succ).1 (habw j).1) hj.1,
            lt_of_le_of_lt hj.2 (max_lt (hab₁ j.succ).2.2 (habw j).2.2)⟩
      have hsupp_v_sub : Function.support v ⊆ C := by
        intro x hx
        by_contra hxC
        apply hx
        simp only [C, mem_ofPred_eq, not_forall] at hxC
        obtain ⟨i, hi⟩ := hxC
        suffices hpair : (∫ t in (a 0)..(x 0), g ((e x).2, t)) = 0 ∧ η (x 0) • w ((e x).2) = 0 by
          dsimp only [v]
          rw [hpair.1, hpair.2, show ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) = 0 from rfl,
            map_zero]
        cases i using Fin.cases with
        | zero =>
          simp only [aC, bC, Fin.cons_zero, mem_Icc, not_and_or, not_le] at hi
          have hη0 : η (x 0) = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            rw [hη_tsupp, mem_closedBall, Real.dist_eq, abs_le]
            intro hcc
            rcases hi with hlt | hgt
            · have : x 0 < c₀ - r₀ := lt_of_lt_of_le hlt (min_le_right _ _)
              linarith [hcc.1]
            · have : c₀ + r₀ < x 0 := lt_of_le_of_lt (le_max_right _ _) hgt
              linarith [hcc.2]
          refine ⟨?_, by simp [hη0]⟩
          rcases hi with hlt | hgt
          · have hzero_on : ∀ t ∈ uIcc (a 0) (x 0), g ((e x).2, t) = 0 := by
              intro t ht
              have ht_lt : t < a0' := lt_of_le_of_lt ht.2 (max_lt ha0' hlt)
              have hφ0 : φ_slice ((e x).2, t) = 0 := hφ_slice_zero_t _ t fun hcc => by
                linarith [hcc.1, min_le_left (a₁ 0) (c₀ - r₀)]
              have hηt : η t = 0 := by
                apply image_eq_zero_of_notMem_tsupport
                rw [hη_tsupp, mem_closedBall, Real.dist_eq, abs_le]
                intro hcc
                linarith [hcc.1, min_le_right (a₁ 0) (c₀ - r₀)]
              simp [g, hφ0, hηt]
            rw [intervalIntegral.integral_congr hzero_on, intervalIntegral.integral_zero]
          · have hx_gt : a 0 ≤ x 0 := by linarith [hab₁ 0, le_max_left (b₁ 0) (c₀ + r₀), hgt]
            rw [intervalIntegral.integral_of_le hx_gt]
            have hcompl : ∀ t ∉ Ioc (a 0) (x 0), g ((e x).2, t) = 0 := by
              intro t ht
              simp only [mem_Ioc, not_and_or, not_le, not_lt] at ht
              have hφ0 : φ_slice ((e x).2, t) = 0 := hφ_slice_zero_t _ t fun hcc => by
                rcases ht with hle | hgt'
                · linarith [(hab₁ 0).1, hcc.1]
                · linarith [le_max_left (b₁ 0) (c₀ + r₀), hcc.2, hgt]
              have hηt : η t = 0 := by
                apply image_eq_zero_of_notMem_tsupport
                intro hmem
                have hoo := hη_sub hmem
                rw [hη_tsupp, mem_closedBall, Real.dist_eq, abs_le] at hmem
                rcases ht with hle | hgt'
                · linarith [hoo.1]
                · linarith [le_max_right (b₁ 0) (c₀ + r₀), hmem.2, hgt]
              simp [g, hφ0, hηt]
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
            have hint1 : Integrable (fun t => φ_slice ((e x).2, t)) volume := by
              refine (hφ_slice_cd.continuous.comp
                (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
              refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a₁ 0) (b := b₁ 0)) fun t ht => ?_
              by_contra hnot
              exact ht (hφ_slice_zero_t _ t hnot)
            have hint2 : Integrable (fun t => η t * ψ ((e x).2)) volume :=
              (hη_cd.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport_normed).mul_const _
            rw [integral_sub hint1 hint2, integral_mul_const, hη_int, one_mul, ← hψ_eq_full, sub_self]
        | succ j =>
          simp only [aC, bC, Fin.cons_succ, mem_Icc, not_and_or, not_le] at hi
          have hy_not₁ : (e x).2 j ∉ Icc (a₁ j.succ) (b₁ j.succ) := by
            rw [show (e x).2 j = x j.succ from rfl, mem_Icc, not_and_or, not_le]
            rcases hi with hlt | hgt
            · exact Or.inl (lt_of_lt_of_le hlt (min_le_left _ _))
            · exact Or.inr (not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hgt))
          have hy_notw : (e x).2 j ∉ Icc (aw j) (bw j) := by
            rw [show (e x).2 j = x j.succ from rfl, mem_Icc, not_and_or, not_le]
            rcases hi with hlt | hgt
            · exact Or.inl (lt_of_lt_of_le hlt (min_le_right _ _))
            · exact Or.inr (not_le.mpr (lt_of_le_of_lt (le_max_right _ _) hgt))
          have hw0 : w ((e x).2) = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            intro hmem
            exact hy_notw (hsupp_w hmem j)
          have hφ0 : ∀ t, φ_slice ((e x).2, t) = 0 := fun t => hφ_slice_zero_y _ t ⟨j, hy_not₁⟩
          have hψ0 : ψ ((e x).2) = 0 := by
            dsimp only [ψ]
            simp [hφ0]
          refine ⟨?_, by simp [hw0]⟩
          simp [g, hφ0, hψ0]
      exact (closure_minimal hsupp_v_sub hC_closed).trans hC_sub
    have hv_div : ∀ x, divergence v x = φ x := by
      intro x
      have hv_diff : DifferentiableAt ℝ v x := hv_cd.differentiable (by simp) x
      rw [divergence_eq_sum_fderiv_coord hv_diff, Fin.sum_univ_succ]
      have hterm0 : fderiv ℝ (fun z => v z 0) x (EuclideanSpace.single 0 1) =
          φ x - η (x 0) * ψ ((e x).2) := by
        have hdiff0 : DifferentiableAt ℝ (fun z => v z 0) x :=
          (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).differentiableAt.comp x hv_diff
        have hline_eq : (fun h : ℝ => v (x + h • EuclideanSpace.single 0 1) 0) =
            fun h : ℝ => ∫ t in (a 0)..(x 0 + h), g ((e x).2, t) := by
          ext h
          dsimp only [v]
          rw [splitFirstEquiv_symm_apply_zero]
          have hx0 : (x + h • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = x 0 + h := by
            simp
          have htail : (e (x + h • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))).2 = (e x).2 := by
            ext j
            change (x + h • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) j.succ = x j.succ
            simp [Fin.succ_ne_zero]
          rw [hx0, htail]
        have hg_cont_t : Continuous (fun t => g ((e x).2, t)) :=
          hg_cd.continuous.comp (continuous_const.prodMk continuous_id)
        have hftc : HasDerivAt (fun s => ∫ t in (a 0)..s, g ((e x).2, t))
            (g ((e x).2, x 0)) (x 0 + 0) := by
          simpa using intervalIntegral.integral_hasDerivAt_right
            (hg_cont_t.intervalIntegrable (a 0) (x 0))
            (hg_cont_t.stronglyMeasurableAtFilter _ _) hg_cont_t.continuousAt
        have hderiv0 : HasDerivAt (fun h : ℝ => v (x + h • EuclideanSpace.single 0 1) 0)
            (g ((e x).2, x 0)) 0 := by
          rw [hline_eq]
          have hshift : HasDerivAt (fun h : ℝ => x 0 + h) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
          simpa [Function.comp_def] using hftc.comp (0 : ℝ) hshift
        rw [fderiv_apply_eq_of_hasDerivAt hdiff0 hderiv0]
        dsimp only [g, φ_slice]
        have hre : e.symm (x 0, (e x).2) = x := by
          have : (x 0, (e x).2) = e x := by rw [splitFirstEquiv_apply]
          rw [this, e.symm_apply_apply]
        rw [hre]
      have hterm_succ : ∀ j : Fin n,
          fderiv ℝ (fun z => v z j.succ) x (EuclideanSpace.single j.succ 1) =
            η (x 0) * fderiv ℝ (fun y => w y j) ((e x).2) (EuclideanSpace.single j 1) := by
        intro j
        have hdiffj : DifferentiableAt ℝ (fun z => v z j.succ) x :=
          (EuclideanSpace.proj j.succ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).differentiableAt.comp x hv_diff
        have hline_eq : (fun h : ℝ => v (x + h • EuclideanSpace.single j.succ 1) j.succ) =
            fun h : ℝ => η (x 0) * w ((e x).2 + h • EuclideanSpace.single j 1) j := by
          ext h
          dsimp only [v]
          rw [splitFirstEquiv_symm_apply_succ, PiLp.smul_apply, smul_eq_mul]
          have hx0 : (x + h • EuclideanSpace.single j.succ (1 : ℝ)) 0 = x 0 := by
            simp [EuclideanSpace.single, (Fin.succ_ne_zero j).symm]
          have htail : (e (x + h • EuclideanSpace.single j.succ (1 : ℝ))).2 =
              (e x).2 + h • EuclideanSpace.single j (1 : ℝ) := by
            ext k
            change (x + h • EuclideanSpace.single j.succ (1 : ℝ)) k.succ =
              x k.succ + h * (EuclideanSpace.single j (1 : ℝ)) k
            simp [EuclideanSpace.single, Fin.succ_inj]
          rw [hx0, htail]
        have hwj_diff : DifferentiableAt ℝ (fun y => w y j) ((e x).2) :=
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt.comp ((e x).2) (hw_cd.differentiable (by simp) _)
        have hline_w : HasDerivAt (fun h : ℝ => (e x).2 + h • EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1)).const_add ((e x).2)
        have hwj_fd : HasFDerivAt (fun y => w y j)
            (fderiv ℝ (fun y => w y j) ((e x).2)) ((e x).2 + (0 : ℝ) • EuclideanSpace.single j 1) := by
          simpa using hwj_diff.hasFDerivAt
        have hderiv_w : HasDerivAt (fun h : ℝ => w ((e x).2 + h • EuclideanSpace.single j 1) j)
            (fderiv ℝ (fun y => w y j) ((e x).2) (EuclideanSpace.single j 1)) 0 := by
          simpa [Function.comp_def] using hwj_fd.comp_hasDerivAt (0 : ℝ) hline_w
        have hderivj : HasDerivAt (fun h : ℝ => v (x + h • EuclideanSpace.single j.succ 1) j.succ)
            (η (x 0) * fderiv ℝ (fun y => w y j) ((e x).2) (EuclideanSpace.single j 1)) 0 := by
          rw [hline_eq]
          exact hderiv_w.const_mul (η (x 0))
        exact fderiv_apply_eq_of_hasDerivAt hdiffj hderivj
      rw [hterm0]
      simp_rw [hterm_succ, ← Finset.mul_sum,
        ← divergence_eq_sum_fderiv_coord (hw_cd.differentiable (by simp) ((e x).2)), hw_div]
      ring
    exact ⟨v, hv_cd, hv_supp, hv_div⟩

/-! ### Ball Divergence Surjectivity -/

/-- Canonical smooth bump centered at `p` with inner radius `s / 4` and outer radius `s / 2`. -/
private noncomputable def cubeBump {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (s : ℝ) (hs : 0 < s) :
    ContDiffBump p :=
  ⟨s / 4, s / 2, by positivity, by linarith⟩

/-- Helper: for any `p ∈ Metric.ball c r` and any smooth `ψ` supported in an open cube
`openCube p s ⊆ Metric.ball c r`, `ψ - (∫ ψ) * ψ₀` is the divergence of a smooth vector field
supported in `Metric.ball c r`, where `ψ₀` is a canonical bump at `c`. -/
private lemma exists_divergence_eq_sub_center_bump {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ₀_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₀)
    (hψ₀_supp : tsupport ψ₀ ⊆ openCube c (r / (2 * ((n : ℝ) + 1))))
    (hψ₀_int : ∫ x, ψ₀ x = 1)
    {p : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s)
    (hcube_sub : openCube p s ⊆ Metric.ball c r)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_supp : tsupport ψ ⊆ openCube p s) :
    ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) v ∧ tsupport v ⊆ Metric.ball c r ∧
      ∀ x, divergence v x = ψ x - (∫ z, ψ z) * ψ₀ x := by
  have hp_ball : p ∈ Metric.ball c r := hcube_sub (fun i => ⟨by linarith, by linarith⟩)
  have hdp_lt : dist p c < r := mem_ball.mp hp_ball
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let ε : ℝ := min ((r - dist p c) / (4 * ((n : ℝ) + 1))) (s / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (half_pos hs)
  have hε_le_r : ((n : ℝ) + 1) * (2 * ε) ≤ (r - dist p c) / 2 := by
    have h1 : ε ≤ (r - dist p c) / (4 * ((n : ℝ) + 1)) := min_le_left _ _
    have h2 : ε * (4 * ((n : ℝ) + 1)) ≤ r - dist p c := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hε_le_s0 : ε / 2 < r / (2 * ((n : ℝ) + 1)) := by
    have h1 : ε ≤ (r - dist p c) / (4 * ((n : ℝ) + 1)) := min_le_left _ _
    have h2 : (r - dist p c) / (4 * ((n : ℝ) + 1)) ≤ r / (4 * ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_right (by linarith [dist_nonneg (x := p) (y := c)]) (by positivity)
    have h3 : ε ≤ r / (4 * ((n : ℝ) + 1)) := h1.trans h2
    have h4 : r / (4 * ((n : ℝ) + 1)) = (r / (2 * ((n : ℝ) + 1))) / 2 := by field_simp; ring
    linarith [div_pos hr (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
  let N : ℕ := Nat.ceil (dist p c / (ε / 2)) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : dist p c / (N : ℝ) < ε / 2 := by
    have h1 : dist p c / (ε / 2) < (N : ℝ) := by
      have hceil : dist p c / (ε / 2) ≤ (Nat.ceil (dist p c / (ε / 2)) : ℝ) := Nat.le_ceil _
      push_cast [N]
      linarith
    exact (div_lt_iff₀ hN_pos).mpr (by
      have := (div_lt_iff₀ (half_pos hε_pos)).mp h1
      linarith)
  let γ : ℕ → EuclideanSpace ℝ (Fin n) := fun k => c + ((k : ℝ) / (N : ℝ)) • (p - c)
  let bμ : (k : ℕ) → ContDiffBump (γ k) := fun k => cubeBump (γ k) ε hε_pos
  let μ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k => (bμ k).normed volume
  have hμ_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (μ k) := fun k => (bμ k).contDiff_normed
  have hμ_int : ∀ k, ∫ x, μ k x = 1 := fun k => (bμ k).integral_normed
  have hμ_tsupp : ∀ k, tsupport (μ k) = Metric.closedBall (γ k) (ε / 2) :=
    fun k => (bμ k).tsupport_normed_eq
  have hγ_cube : ∀ k ≤ N, openCube (γ k) (2 * ε) ⊆ Metric.ball c r := by
    intro k hk x hx
    have h1 : dist x (γ k) < ((n : ℝ) + 1) * (2 * ε) :=
      mem_ball.mp (openCube_subset_ball (γ k) (by positivity) hx)
    have h2 : dist (γ k) c ≤ dist p c := by
      rw [dist_eq_norm, show γ k - c = ((k : ℝ) / (N : ℝ)) • (p - c) by dsimp [γ]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm]
      have hkn : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
      nlinarith [dist_nonneg (x := p) (y := c)]
    rw [mem_ball]
    calc dist x c ≤ dist x (γ k) + dist (γ k) c := dist_triangle x (γ k) c
      _ < ((n : ℝ) + 1) * (2 * ε) + dist p c := by linarith
      _ ≤ (r - dist p c) / 2 + dist p c := by linarith
      _ < r := by linarith
  have hstep : ∀ k < N, ∃ w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) w ∧ tsupport w ⊆ Metric.ball c r ∧
      ∀ x, divergence w x = μ (k + 1) x - μ k x := by
    intro k hk
    have hcube_k : openCube (γ k) (2 * ε) ⊆ Metric.ball c r := hγ_cube k hk.le
    have hsupp_k : tsupport (μ k) ⊆ openCube (γ k) (2 * ε) := by
      rw [hμ_tsupp k]
      exact closedBall_subset_openCube (γ k) (by linarith)
    have hsupp_k1 : tsupport (μ (k + 1)) ⊆ openCube (γ k) (2 * ε) := by
      rw [hμ_tsupp (k + 1)]
      refine (Metric.closedBall_subset_closedBall' ?_).trans
        (closedBall_subset_openCube (γ k) (by linarith : ε < 2 * ε))
      have hd : dist (γ (k + 1)) (γ k) = dist p c / (N : ℝ) := by
        rw [dist_eq_norm]
        have hdiff : γ (k + 1) - γ k = ((1 : ℝ) / (N : ℝ)) • (p - c) := by
          dsimp [γ]
          rw [show (c + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (p - c)) -
              (c + ((k : ℝ) / (N : ℝ)) • (p - c)) =
              ((((k + 1 : ℕ) : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ))) • (p - c) by
            rw [sub_smul]; abel]
          congr 1
          push_cast
          ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm]
        ring
      linarith
    have hdiff_supp : tsupport (fun x => μ (k + 1) x - μ k x) ⊆ openCube (γ k) (2 * ε) :=
      (tsupport_sub (μ (k + 1)) (μ k)).trans (union_subset hsupp_k1 hsupp_k)
    have hdiff_int : ∫ x, (μ (k + 1) x - μ k x) = 0 := by
      have hi1 : Integrable (μ (k + 1)) volume :=
        (hμ_cd (k + 1)).continuous.integrable_of_hasCompactSupport (bμ (k + 1)).hasCompactSupport_normed
      have hi0 : Integrable (μ k) volume :=
        (hμ_cd k).continuous.integrable_of_hasCompactSupport (bμ k).hasCompactSupport_normed
      rw [integral_sub hi1 hi0, hμ_int (k + 1), hμ_int k, sub_self]
    obtain ⟨w, hw_cd, hw_supp, hw_div⟩ :=
      exists_divergence_eq_on_box (fun i => by linarith : ∀ i, γ k i - 2 * ε < γ k i + 2 * ε)
        ((hμ_cd (k + 1)).sub (hμ_cd k)) hdiff_supp hdiff_int
    exact ⟨w, hw_cd, hw_supp.trans hcube_k, hw_div⟩
  choose w_step hw_step_cd hw_step_supp hw_step_div using
    fun k : Fin N => hstep k.1 k.2
  let w_chain : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => ∑ k : Fin N, w_step k x
  have hw_chain_cd : ContDiff ℝ (⊤ : ℕ∞) w_chain :=
    ContDiff.sum fun k _ => hw_step_cd k
  have hw_chain_supp : tsupport w_chain ⊆ Metric.ball c r := by
    have hsub : tsupport w_chain ⊆ ⋃ k : Fin N, tsupport (w_step k) := by
      have hcl : IsClosed (⋃ k : Fin N, tsupport (w_step k)) :=
        isClosed_iUnion_of_finite fun k => isClosed_tsupport _
      refine closure_minimal (fun x hx => ?_) hcl
      by_contra hnot
      apply hx
      simp only [mem_iUnion, not_exists] at hnot
      exact Finset.sum_eq_zero fun k _ => image_eq_zero_of_notMem_tsupport (hnot k)
    exact hsub.trans (iUnion_subset fun k => hw_step_supp k)
  have hw_chain_div : ∀ x, divergence w_chain x = μ N x - μ 0 x := by
    intro x
    have hsum_div : ∀ (S : Finset (Fin N)),
        divergence (fun z => ∑ k ∈ S, w_step k z) x = ∑ k ∈ S, divergence (w_step k) x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [divergence]
      | insert a S ha ih =>
        have hfun : (fun z => ∑ k ∈ insert a S, w_step k z) =
            fun z => w_step a z + ∑ k ∈ S, w_step k z := by
          funext z; exact Finset.sum_insert ha
        rw [hfun, divergence_add ((hw_step_cd a).differentiable (by simp) x)
          ((ContDiff.sum fun k _ => hw_step_cd k).differentiable (by simp) x),
          ih, Finset.sum_insert ha]
    rw [hsum_div Finset.univ]
    simp_rw [hw_step_div]
    rw [Fin.sum_univ_eq_sum_range (fun k => μ (k + 1) x - μ k x) N]
    exact Finset.sum_range_sub (fun k => μ k x) N
  have hγN : γ N = p := by
    dsimp [γ]
    rw [div_self hN_pos.ne', one_smul, add_sub_cancel]
  have hμN_supp : tsupport (μ N) ⊆ openCube p s := by
    rw [hμ_tsupp N, hγN]
    exact closedBall_subset_openCube p
      (by linarith [min_le_right ((r - dist p c) / (4 * ((n : ℝ) + 1))) (s / 2)])
  have hψ_comp : HasCompactSupport ψ :=
    ((isBounded_ball.subset (openCube_subset_ball p hs)).subset hψ_supp).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport ψ) subset_closure
  have hinit_int : ∫ x, (ψ x - (∫ z, ψ z) * μ N x) = 0 := by
    have hi1 : Integrable ψ volume := hψ_cd.continuous.integrable_of_hasCompactSupport hψ_comp
    have hi2 : Integrable (fun x => (∫ z, ψ z) * μ N x) volume :=
      ((hμ_cd N).continuous.integrable_of_hasCompactSupport (bμ N).hasCompactSupport_normed).const_mul _
    rw [integral_sub hi1 hi2, integral_const_mul, hμ_int N, mul_one, sub_self]
  have hinit_supp : tsupport (fun x => ψ x - (∫ z, ψ z) * μ N x) ⊆ openCube p s := by
    refine (tsupport_sub ψ (fun x => (∫ z, ψ z) * μ N x)).trans (union_subset hψ_supp ?_)
    exact tsupport_mul_subset_right.trans hμN_supp
  obtain ⟨w_init, hw_init_cd, hw_init_supp, hw_init_div⟩ :=
    exists_divergence_eq_on_box (fun i => by linarith : ∀ i, p i - s < p i + s)
      (hψ_cd.sub (contDiff_const.mul (hμ_cd N))) hinit_supp hinit_int
  have hγ0 : γ 0 = c := by simp [γ]
  have hμ0_supp : tsupport (μ 0) ⊆ openCube c (r / (2 * ((n : ℝ) + 1))) := by
    rw [hμ_tsupp 0, hγ0]
    exact closedBall_subset_openCube c hε_le_s0
  have hcube0_sub : openCube c (r / (2 * ((n : ℝ) + 1))) ⊆ Metric.ball c r := by
    refine (openCube_subset_ball c (by positivity)).trans (Metric.ball_subset_ball ?_)
    have h1 : ((n : ℝ) + 1) * (r / (2 * ((n : ℝ) + 1))) = r / 2 := by field_simp
    linarith
  have hψ₀_comp : HasCompactSupport ψ₀ :=
    ((isBounded_ball.subset hcube0_sub).subset hψ₀_supp).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport ψ₀) subset_closure
  have hend_int : ∫ x, (μ 0 x - ψ₀ x) = 0 := by
    have hi1 : Integrable (μ 0) volume :=
      (hμ_cd 0).continuous.integrable_of_hasCompactSupport (bμ 0).hasCompactSupport_normed
    have hi2 : Integrable ψ₀ volume := hψ₀_cd.continuous.integrable_of_hasCompactSupport hψ₀_comp
    rw [integral_sub hi1 hi2, hμ_int 0, hψ₀_int, sub_self]
  have hend_supp : tsupport (fun x => μ 0 x - ψ₀ x) ⊆ openCube c (r / (2 * ((n : ℝ) + 1))) :=
    (tsupport_sub (μ 0) ψ₀).trans (union_subset hμ0_supp hψ₀_supp)
  obtain ⟨w_end, hw_end_cd, hw_end_supp, hw_end_div⟩ :=
    exists_divergence_eq_on_box
      (fun i => by linarith [div_pos hr (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))])
      ((hμ_cd 0).sub hψ₀_cd) hend_supp hend_int
  let I : ℝ := ∫ z, ψ z
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => w_init x + I • (w_chain x + w_end x)
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v :=
    hw_init_cd.add ((hw_chain_cd.add hw_end_cd).const_smul I)
  refine ⟨v, hv_cd, ?_, fun x => ?_⟩
  · have hsub1 : tsupport (fun x => w_chain x + w_end x) ⊆ Metric.ball c r :=
      (tsupport_add w_chain w_end).trans (union_subset hw_chain_supp (hw_end_supp.trans hcube0_sub))
    have hsub2 : tsupport (fun x => I • (w_chain x + w_end x)) ⊆ Metric.ball c r := by
      refine (closure_minimal ?_ (isClosed_tsupport (fun x => w_chain x + w_end x))).trans hsub1
      intro x hx
      refine subset_closure fun h0 => hx ?_
      simp [h0]
    exact (tsupport_add w_init _).trans (union_subset (hw_init_supp.trans hcube_sub) hsub2)
  · rw [divergence_add (hw_init_cd.differentiable (by simp) x)
      (((hw_chain_cd.add hw_end_cd).const_smul I).differentiable (by simp) x),
      divergence_smul I ((hw_chain_cd.add hw_end_cd).differentiable (by simp) x),
      divergence_add (hw_chain_cd.differentiable (by simp) x)
        (hw_end_cd.differentiable (by simp) x),
      hw_init_div x, hw_chain_div x, hw_end_div x]
    ring

/-- **Ball Divergence Surjectivity** (Fonseca–Gangbo Ch. 1; Deimling Ch. 1;
Outerelo–Ruiz Ch. IV §1): On any open ball `Metric.ball c r ⊂ ℝⁿ` (`r > 0`), every smooth
function `φ` with `tsupport φ ⊆ Metric.ball c r` and `∫ x, φ x = 0` equals `divergence v` for a
smooth vector field `v` with `tsupport v ⊆ Metric.ball c r`. -/
theorem exists_divergence_eq_on_ball {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : tsupport φ ⊆ Metric.ball c r)
    (hφ_int : ∫ x, φ x = 0) :
    ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) v ∧ tsupport v ⊆ Metric.ball c r ∧ ∀ x, divergence v x = φ x := by
  set K := tsupport φ
  have hK_comp : IsCompact K :=
    (isBounded_ball.subset hφ_supp).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport φ) subset_closure
  let s₀ : ℝ := r / (2 * ((n : ℝ) + 1))
  have hs₀_pos : 0 < s₀ := div_pos hr (by positivity)
  let bump₀ : ContDiffBump c := cubeBump c s₀ hs₀_pos
  let ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ := bump₀.normed volume
  have hψ₀_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₀ := bump₀.contDiff_normed
  have hψ₀_int : ∫ x, ψ₀ x = 1 := bump₀.integral_normed
  have hψ₀_supp : tsupport ψ₀ ⊆ openCube c s₀ := by
    rw [bump₀.tsupport_normed_eq]
    exact closedBall_subset_openCube c (by dsimp [bump₀, cubeBump]; linarith)
  let s_of : EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
    (r - dist p c) / (2 * ((n : ℝ) + 1))
  have hs_pos : ∀ p ∈ K, 0 < s_of p := fun p hp =>
    div_pos (sub_pos.mpr (mem_ball.mp (hφ_supp hp))) (by positivity)
  have hcube_sub : ∀ p ∈ K, openCube p (s_of p) ⊆ Metric.ball c r := by
    intro p hp x hx
    have h1 : dist x p < ((n : ℝ) + 1) * s_of p :=
      mem_ball.mp (openCube_subset_ball p (hs_pos p hp) hx)
    have h2 : ((n : ℝ) + 1) * s_of p = (r - dist p c) / 2 := by
      dsimp [s_of]; field_simp
    rw [mem_ball]
    calc dist x c ≤ dist x p + dist p c := dist_triangle x p c
      _ < (r - dist p c) / 2 + dist p c := by linarith
      _ < r := by linarith [mem_ball.mp (hφ_supp hp)]
  obtain ⟨t, ht_K, ht_fin, ht_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun p _ => isOpen_ball (x := p) (ε := s_of p / 4))
    (fun p hp => mem_biUnion hp (mem_ball_self (by linarith [hs_pos p hp])))
  let tf : Finset (EuclideanSpace ℝ (Fin n)) := ht_fin.toFinset
  have htf_K : ∀ p ∈ tf, p ∈ K := fun p hp => ht_K (ht_fin.mem_toFinset.mp hp)
  let b : {p // p ∈ tf} → EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
    (cubeBump p.1 (s_of p.1) (hs_pos p.1 (htf_K p.1 p.2)))
  have hb_cd : ∀ p : {p // p ∈ tf}, ContDiff ℝ (⊤ : ℕ∞) (b p) := fun p =>
    (cubeBump p.1 (s_of p.1) (hs_pos p.1 (htf_K p.1 p.2))).contDiff
  have hb_nonneg : ∀ (p : {p // p ∈ tf}) x, 0 ≤ b p x := fun p _ =>
    (cubeBump p.1 (s_of p.1) (hs_pos p.1 (htf_K p.1 p.2))).nonneg
  have hb_one : ∀ (p : {p // p ∈ tf}) x, x ∈ Metric.ball p.1 (s_of p.1 / 4) → b p x = 1 :=
    fun p _ hx => (cubeBump p.1 (s_of p.1) (hs_pos p.1 (htf_K p.1 p.2))).one_of_mem_closedBall
      (ball_subset_closedBall hx)
  have hb_tsupp : ∀ p : {p // p ∈ tf}, tsupport (b p) ⊆ openCube p.1 (s_of p.1) := by
    intro p
    rw [(cubeBump p.1 (s_of p.1) (hs_pos p.1 (htf_K p.1 p.2))).tsupport_eq]
    exact closedBall_subset_openCube p.1 (by dsimp [cubeBump]; linarith [hs_pos p.1 (htf_K p.1 p.2)])
  let V : Set (EuclideanSpace ℝ (Fin n)) := ⋃ p ∈ tf, Metric.ball p (s_of p / 4)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
  have hK_sub_V : K ⊆ V := by
    intro x hx
    have hx' := ht_cov hx
    simp only [mem_iUnion, exists_prop] at hx'
    obtain ⟨p, hpt, hxp⟩ := hx'
    exact mem_biUnion (ht_fin.mem_toFinset.mpr hpt) hxp
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ p ∈ tf.attach, b p x
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := ContDiff.sum fun p _ => hb_cd p
  have hS_pos : ∀ x ∈ V, 0 < S x := by
    intro x hx
    simp only [V, mem_iUnion] at hx
    obtain ⟨p, hptf, hxp⟩ := hx
    let p' : {q // q ∈ tf} := ⟨p, hptf⟩
    have h1 : b p' x = 1 := hb_one p' x hxp
    have hle : b p' x ≤ S x :=
      Finset.single_le_sum (f := fun q : {q // q ∈ tf} => b q x)
        (fun q _ => hb_nonneg q x) (Finset.mem_attach tf p')
    linarith
  let φ_piece : {p // p ∈ tf} → EuclideanSpace ℝ (Fin n) → ℝ := fun p x =>
    if x ∈ V then (b p x / S x) * φ x else 0
  have hpiece_cd : ∀ p : {p // p ∈ tf}, ContDiff ℝ (⊤ : ℕ∞) (φ_piece p) := by
    intro p
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxV : x ∈ V
    · have hev : φ_piece p =ᶠ[𝓝 x] fun z => (b p z / S z) * φ z := by
        filter_upwards [hV_open.mem_nhds hxV] with z hz
        simp [φ_piece, hz]
      exact (((hb_cd p).contDiffAt.div hS_cd.contDiffAt (hS_pos x hxV).ne').mul
        hφ_cd.contDiffAt).congr_of_eventuallyEq hev
    · have hxK : x ∉ K := fun h => hxV (hK_sub_V h)
      have hev : φ_piece p =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxK] with z hz
        have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [φ_piece, hφz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hpiece_supp : ∀ p : {p // p ∈ tf}, tsupport (φ_piece p) ⊆ openCube p.1 (s_of p.1) := by
    intro p
    refine (closure_minimal ?_ (isClosed_tsupport (b p))).trans (hb_tsupp p)
    intro x hx
    by_contra hnot
    apply hx
    have hb0 : b p x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [φ_piece, hb0]
  have hpiece_sum : ∀ x, ∑ p ∈ tf.attach, φ_piece p x = φ x := by
    intro x
    by_cases hxV : x ∈ V
    · simp only [φ_piece, hxV, ↓reduceIte, ← Finset.sum_mul, ← Finset.sum_div]
      change (S x / S x) * φ x = φ x
      rw [div_self (hS_pos x hxV).ne', one_mul]
    · have hxK : x ∉ K := fun h => hxV (hK_sub_V h)
      have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp [φ_piece, hxV, hφx]
  have hpiece_sol : ∀ p : {p // p ∈ tf},
      ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiff ℝ (⊤ : ℕ∞) v ∧ tsupport v ⊆ Metric.ball c r ∧
        ∀ x, divergence v x = φ_piece p x - (∫ z, φ_piece p z) * ψ₀ x := fun p =>
    exists_divergence_eq_sub_center_bump c hr ψ₀ hψ₀_cd hψ₀_supp hψ₀_int
      (hs_pos p.1 (htf_K p.1 p.2)) (hcube_sub p.1 (htf_K p.1 p.2))
      (hpiece_cd p) (hpiece_supp p)
  choose v_piece hv_piece_cd hv_piece_supp hv_piece_div using hpiece_sol
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => ∑ p ∈ tf.attach, v_piece p x
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := ContDiff.sum fun p _ => hv_piece_cd p
  have hv_supp : tsupport v ⊆ Metric.ball c r := by
    have hsub : tsupport v ⊆ ⋃ p ∈ tf.attach, tsupport (v_piece p) := by
      have hcl : IsClosed (⋃ p ∈ tf.attach, tsupport (v_piece p)) :=
        Set.Finite.isClosed_biUnion tf.attach.finite_toSet fun p _ => isClosed_tsupport _
      refine closure_minimal (fun x hx => ?_) hcl
      by_contra hnot
      apply hx
      simp only [mem_iUnion, not_exists] at hnot
      exact Finset.sum_eq_zero fun p hp => image_eq_zero_of_notMem_tsupport (hnot p hp)
    exact hsub.trans (iUnion₂_subset fun p _ => hv_piece_supp p)
  have hpiece_int_sum : ∑ p ∈ tf.attach, ∫ z, φ_piece p z = 0 := by
    have hint : ∀ p ∈ tf.attach, Integrable (φ_piece p) volume := fun p _ => by
      have hcomp : HasCompactSupport (φ_piece p) :=
        ((isBounded_ball.subset (hcube_sub p.1 (htf_K p.1 p.2))).subset
          (hpiece_supp p)).isCompact_closure.of_isClosed_subset
          (isClosed_tsupport (φ_piece p)) subset_closure
      exact (hpiece_cd p).continuous.integrable_of_hasCompactSupport hcomp
    rw [← integral_finsetSum tf.attach hint]
    simp_rw [hpiece_sum]
    exact hφ_int
  have hv_div : ∀ x, divergence v x = φ x := by
    intro x
    have hsum_div : ∀ (T : Finset {p // p ∈ tf}),
        divergence (fun z => ∑ p ∈ T, v_piece p z) x = ∑ p ∈ T, divergence (v_piece p) x := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [divergence]
      | insert a T ha ih =>
        have hfun : (fun z => ∑ p ∈ insert a T, v_piece p z) =
            fun z => v_piece a z + ∑ p ∈ T, v_piece p z := by
          funext z; exact Finset.sum_insert ha
        rw [hfun, divergence_add ((hv_piece_cd a).differentiable (by simp) x)
          ((ContDiff.sum fun p _ => hv_piece_cd p).differentiable (by simp) x),
          ih, Finset.sum_insert ha]
    rw [hsum_div tf.attach]
    simp_rw [hv_piece_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hpiece_sum, hpiece_int_sum,
      zero_mul, sub_zero]
  exact ⟨v, hv_cd, hv_supp, hv_div⟩

end TruthMines.Core.Topology.BrouwerDegree
