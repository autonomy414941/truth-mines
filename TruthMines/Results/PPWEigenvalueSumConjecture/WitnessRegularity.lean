module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import TruthMines.Results.PPWEigenvalueSumConjecture.PiecewiseBartaCalculus

/-!
# Regularity, Truncated Cutoff Templates, and Hadamard Bessel Extensions

Provides the exact polynomial derivative identities (`chebT`, `bivarChebP`, `poly1DP`),
compactly supported `C¹` / continuous cutoff templates (`truncEllWeight`, `truncEllDrift1`,
`truncEllDrift2`, `radCutField`), global `C^∞` Hadamard factorizations at `t = 1`, and
Bessel ODE identities required to construct `AnisotropicBartaWitness` across all 9 slabs
of `PlanarPPWBartaCoverHolds`.
-/


@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped BigOperators Real
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

noncomputable section

/-! ## 1. Exact Polynomial Calculus (`chebT`, `bivarChebP`, `poly1DP`) -/

lemma contDiff_chebT : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (chebT k)
  | 0 => contDiff_const
  | 1 => (contDiff_const.mul contDiff_id).sub contDiff_const
  | k + 2 =>
    ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_chebT (k + 1))).sub (contDiff_chebT k)

lemma contDiff_chebTD1 : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (chebTD1 k)
  | 0 => contDiff_const
  | 1 => contDiff_const
  | k + 2 =>
    ((contDiff_const.mul (contDiff_chebT (k + 1))).add
      ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
        (contDiff_chebTD1 (k + 1)))).sub (contDiff_chebTD1 k)

lemma contDiff_chebTD2 : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (chebTD2 k)
  | 0 => contDiff_const
  | 1 => contDiff_const
  | k + 2 =>
    ((contDiff_const.mul (contDiff_chebTD1 (k + 1))).add
      ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
        (contDiff_chebTD2 (k + 1)))).sub (contDiff_chebTD2 k)

lemma hasDerivAt_chebT : ∀ (k : ℕ) (v : ℝ), HasDerivAt (chebT k) (chebTD1 k v) v
  | 0, v => hasDerivAt_const v (1 : ℝ)
  | 1, v => by
    simpa [chebT, chebTD1] using ((hasDerivAt_id' v).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  | k + 2, v => by
    have hlin : HasDerivAt (fun s : ℝ => 2 * (2 * s - 1)) 4 v := by
      have h := (((hasDerivAt_id' v).const_mul (2 : ℝ)).sub_const (1 : ℝ)).const_mul (2 : ℝ)
      exact h.congr_deriv (by ring)
    have h1 := hasDerivAt_chebT (k + 1) v
    have h0 := hasDerivAt_chebT k v
    exact ((hlin.mul h1).sub h0).congr_deriv (by dsimp [chebTD1])

lemma hasDerivAt_chebTD1 : ∀ (k : ℕ) (v : ℝ), HasDerivAt (chebTD1 k) (chebTD2 k v) v
  | 0, v => hasDerivAt_const v (0 : ℝ)
  | 1, v => hasDerivAt_const v (2 : ℝ)
  | k + 2, v => by
    have hlin : HasDerivAt (fun s : ℝ => 2 * (2 * s - 1)) 4 v := by
      have h := (((hasDerivAt_id' v).const_mul (2 : ℝ)).sub_const (1 : ℝ)).const_mul (2 : ℝ)
      exact h.congr_deriv (by ring)
    have ht1 := (hasDerivAt_chebT (k + 1) v).const_mul 4
    have hd1 := hasDerivAt_chebTD1 (k + 1) v
    have hd0 := hasDerivAt_chebTD1 k v
    exact ((ht1.add (hlin.mul hd1)).sub hd0).congr_deriv (by dsimp [chebTD2]; ring)

lemma contDiff_bivarChebP (deg offset : ℕ) (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => bivarChebP deg offset cs denom p.1 p.2) := by
  unfold bivarChebP
  refine ContDiff.sum (fun d _ => ContDiff.sum (fun a _ => ?_))
  exact (contDiff_const.mul ((contDiff_chebT a).comp contDiff_fst)).mul
    ((contDiff_chebT (d - a)).comp contDiff_snd)

lemma hasFDerivAt_bivarChebP (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) :
    HasFDerivAt (fun p : Plane => bivarChebP deg offset cs denom p.1 p.2)
      ((bivarChebPx deg offset cs denom x z) • fst ℝ ℝ ℝ +
       (bivarChebPz deg offset cs denom x z) • snd ℝ ℝ ℝ) (x, z) := by
  unfold bivarChebP bivarChebPx bivarChebPz
  have hsum : HasFDerivAt
      (fun p : Plane => ∑ d ∈ Finset.range (deg + 1), ∑ a ∈ Finset.range (d + 1),
        certCoeff cs denom (offset + d * (d + 1) / 2 + a) * chebT a p.1 * chebT (d - a) p.2)
      (∑ d ∈ Finset.range (deg + 1), ∑ a ∈ Finset.range (d + 1),
        ((certCoeff cs denom (offset + d * (d + 1) / 2 + a) * chebTD1 a x * chebT (d - a) z) •
          fst ℝ ℝ ℝ +
         (certCoeff cs denom (offset + d * (d + 1) / 2 + a) * chebT a x * chebTD1 (d - a) z) •
          snd ℝ ℝ ℝ)) (x, z) := by
    refine HasFDerivAt.fun_sum (fun d _ => HasFDerivAt.fun_sum (fun a _ => ?_))
    have hx : HasFDerivAt (fun p : Plane => chebT a p.1)
        ((chebTD1 a x) • fst ℝ ℝ ℝ) (x, z) :=
      HasDerivAt.comp_hasFDerivAt (x, z) (hasDerivAt_chebT a x) ((fst ℝ ℝ ℝ).hasFDerivAt)
    have hz : HasFDerivAt (fun p : Plane => chebT (d - a) p.2)
        ((chebTD1 (d - a) z) • snd ℝ ℝ ℝ) (x, z) :=
      HasDerivAt.comp_hasFDerivAt (x, z) (hasDerivAt_chebT (d - a) z) ((snd ℝ ℝ ℝ).hasFDerivAt)
    refine ((hx.const_mul (certCoeff cs denom (offset + d * (d + 1) / 2 + a))).mul hz).congr_fderiv ?_
    refine ContinuousLinearMap.ext (fun v => ?_)
    simp [smul_eq_mul]; ring
  refine hsum.congr_fderiv ?_
  ext <;> simp [smul_eq_mul]

lemma hasDerivAt_bivarChebP_x (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) :
    HasDerivAt (fun s => bivarChebP deg offset cs denom s z)
      (bivarChebPx deg offset cs denom x z) x := by
  unfold bivarChebP bivarChebPx
  refine HasDerivAt.fun_sum (fun d _ => HasDerivAt.fun_sum (fun a _ => ?_))
  exact (((hasDerivAt_chebT a x).const_mul _).mul_const _).congr_deriv (by ring)

lemma hasDerivAt_bivarChebPx_x (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) :
    HasDerivAt (fun s => bivarChebPx deg offset cs denom s z)
      (bivarChebPxx deg offset cs denom x z) x := by
  unfold bivarChebPx bivarChebPxx
  refine HasDerivAt.fun_sum (fun d _ => HasDerivAt.fun_sum (fun a _ => ?_))
  exact (((hasDerivAt_chebTD1 a x).const_mul _).mul_const _).congr_deriv (by ring)

lemma hasDerivAt_bivarChebP_z (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) :
    HasDerivAt (fun s => bivarChebP deg offset cs denom x s)
      (bivarChebPz deg offset cs denom x z) z := by
  unfold bivarChebP bivarChebPz
  refine HasDerivAt.fun_sum (fun d _ => HasDerivAt.fun_sum (fun a _ => ?_))
  exact ((hasDerivAt_chebT (d - a) z).const_mul _).congr_deriv (by ring)

lemma hasDerivAt_bivarChebPz_z (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) :
    HasDerivAt (fun s => bivarChebPz deg offset cs denom x s)
      (bivarChebPzz deg offset cs denom x z) z := by
  unfold bivarChebPz bivarChebPzz
  refine HasDerivAt.fun_sum (fun d _ => HasDerivAt.fun_sum (fun a _ => ?_))
  exact ((hasDerivAt_chebTD1 (d - a) z).const_mul _).congr_deriv (by ring)

lemma contDiff_poly1DP (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly1DP cs denom) := by
  unfold poly1DP
  exact ContDiff.sum (fun k _ => contDiff_const.mul (contDiff_id.pow k))

lemma contDiff_poly1DD1 (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly1DD1 cs denom) := by
  unfold poly1DD1
  refine ContDiff.sum (fun k _ => ?_)
  by_cases hk : k = 0
  · simp [hk]; exact contDiff_const
  · simp [hk]; exact contDiff_const.mul (contDiff_id.pow (k - 1))

lemma contDiff_poly1DD2 (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly1DD2 cs denom) := by
  unfold poly1DD2
  refine ContDiff.sum (fun k _ => ?_)
  by_cases hk : k ≤ 1
  · simp [hk]; exact contDiff_const
  · simp [hk]; exact contDiff_const.mul (contDiff_id.pow (k - 2))

lemma hasDerivAt_poly1DP (cs : Array ℤ) (denom t : ℝ) :
    HasDerivAt (poly1DP cs denom) (poly1DD1 cs denom t) t := by
  unfold poly1DP poly1DD1
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  cases k with
  | zero => simpa using hasDerivAt_const t (certCoeff cs denom 0 * 1)
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    refine ((hasDerivAt_pow (m + 1) t).const_mul (certCoeff cs denom (m + 1))).congr_deriv ?_
    push_cast; ring

lemma hasDerivAt_poly1DD1 (cs : Array ℤ) (denom t : ℝ) :
    HasDerivAt (poly1DD1 cs denom) (poly1DD2 cs denom t) t := by
  unfold poly1DD1 poly1DD2
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  cases k with
  | zero => simpa using hasDerivAt_const t (0 : ℝ)
  | succ m =>
    cases m with
    | zero => simpa using hasDerivAt_const t ((1 : ℝ) * certCoeff cs denom 1 * 1)
    | succ j =>
      have hne0 : j + 1 + 1 ≠ 0 := by omega
      have hnotle : ¬ (j + 1 + 1 ≤ 1) := by omega
      simp only [hne0, hnotle, ↓reduceIte, Nat.add_sub_cancel]
      refine ((hasDerivAt_pow (j + 1) t).const_mul
        (((j + 1 + 1 : ℕ) : ℝ) * certCoeff cs denom (j + 1 + 1))).congr_deriv ?_
      push_cast; ring

/-! ## 2. Global `C^∞` Hadamard Division at `t = 1` and Compact-Support Bounds -/

private def hadamardInt (ρ g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ρ s * g (1 + s * (t - 1))

private lemma continuous_hadamardInt {ρ g : ℝ → ℝ} (hρ : Continuous ρ) (hg : Continuous g) :
    Continuous (hadamardInt ρ g) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have heq : hadamardInt ρ g =
      fun t => ∫ s : ℝ, ρ s * g (1 + s * (t - 1)) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    ext t; unfold hadamardInt; exact intervalIntegral.integral_of_le zero_le_one
  rw [heq]
  let R : ℝ := 1 + (|t₀| + 2)
  obtain ⟨Mρ, hMρ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hρ.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hg.continuousOn
  let B : ℝ := max Mρ 0 * max Mg 0
  have hmeas : ∀ᶠ t : ℝ in 𝓝 t₀,
      AEStronglyMeasurable (fun s : ℝ => ρ s * g (1 + s * (t - 1)))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
    Eventually.of_forall (fun t =>
      (hρ.mul (hg.comp (continuous_const.add (continuous_id.mul continuous_const)))).aestronglyMeasurable)
  have hdom : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ᵐ s : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ‖ρ s * g (1 + s * (t - 1))‖ ≤ B := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, hs.2⟩
    have ht_bd : |t - 1| ≤ |t₀| + 2 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h1 := abs_sub_le t t₀ 1
      have h2 := abs_sub_le t₀ 0 1
      norm_num at h2
      linarith
    have harg_cc : 1 + s * (t - 1) ∈ Icc (-R) R := by
      have habs : |1 + s * (t - 1)| ≤ R := by
        calc
          |1 + s * (t - 1)| ≤ |1| + |s * (t - 1)| := abs_add_le _ _
          _ = 1 + |s| * |t - 1| := by rw [abs_one, abs_mul]
          _ ≤ 1 + 1 * (|t₀| + 2) := by
                rw [abs_of_nonneg hs_cc.1]
                nlinarith [hs_cc.2, ht_bd, abs_nonneg (t - 1)]
          _ = R := by dsimp [R]; ring
      exact abs_le.mp habs
    rw [Real.norm_eq_abs, abs_mul]
    have b1 : |ρ s| ≤ max Mρ 0 := (Real.norm_eq_abs _ ▸ hMρ s hs_cc).trans (le_max_left _ _)
    have b2 : |g (1 + s * (t - 1))| ≤ max Mg 0 :=
      (Real.norm_eq_abs _ ▸ hMg _ harg_cc).trans (le_max_left _ _)
    exact mul_le_mul b1 b2 (abs_nonneg _) (le_max_right _ _)
  have hintB : Integrable (fun _ : ℝ => B) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrableOn_const (by simp)
  refine MeasureTheory.continuousAt_of_dominated hmeas hdom hintB ?_
  exact ae_of_all _ (fun s =>
    (continuous_const.mul (hg.comp (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))))).continuousAt)

private lemma hasDerivAt_hadamardInt {ρ g : ℝ → ℝ} (hρ : Continuous ρ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (t₀ : ℝ) :
    HasDerivAt (hadamardInt ρ g) (hadamardInt (fun s => s * ρ s) (deriv g) t₀) t₀ := by
  have heq : hadamardInt ρ g =
      fun t => ∫ s : ℝ, ρ s * g (1 + s * (t - 1)) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    ext t; unfold hadamardInt; exact intervalIntegral.integral_of_le zero_le_one
  have heq' : hadamardInt (fun s => s * ρ s) (deriv g) t₀ =
      ∫ s : ℝ, (s * ρ s * deriv g (1 + s * (t₀ - 1))) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    unfold hadamardInt; exact intervalIntegral.integral_of_le zero_le_one
  rw [heq, heq']
  have hdg_cont : Continuous (deriv g) := (contDiff_top_deriv hg).continuous
  let R : ℝ := 1 + (|t₀| + 2)
  obtain ⟨Mρ, hMρ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (continuous_id.mul hρ).continuousOn
  obtain ⟨Mdg, hMdg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hdg_cont.continuousOn
  let B : ℝ := max Mρ 0 * max Mdg 0
  have hintF0 : Integrable (fun s : ℝ => ρ s * g (1 + s * (t₀ - 1)))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((hρ.mul (hg.continuous.comp (continuous_const.add
      (continuous_id.mul continuous_const)))).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s => ρ s * g (1 + s * (t - 1)))
    (F' := fun t s => s * ρ s * deriv g (1 + s * (t - 1)))
    (s := Metric.ball t₀ 1) (bound := fun _ => B)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall (fun t =>
      (hρ.mul (hg.continuous.comp (continuous_const.add
        (continuous_id.mul continuous_const)))).aestronglyMeasurable))
    hintF0
    (((continuous_id.mul hρ).mul (hdg_cont.comp (continuous_const.add
      (continuous_id.mul continuous_const)))).aestronglyMeasurable)
    ?_ (integrableOn_const (by simp)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs t ht
    have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, hs.2⟩
    have ht_bd : |t - 1| ≤ |t₀| + 2 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h1 := abs_sub_le t t₀ 1
      have h2 := abs_sub_le t₀ 0 1
      norm_num at h2
      linarith
    have harg_cc : 1 + s * (t - 1) ∈ Icc (-R) R := by
      refine abs_le.mp ?_
      calc
        |1 + s * (t - 1)| ≤ |1| + |s * (t - 1)| := abs_add_le _ _
        _ = 1 + |s| * |t - 1| := by rw [abs_one, abs_mul]
        _ ≤ 1 + 1 * (|t₀| + 2) := by
              rw [abs_of_nonneg hs_cc.1]
              nlinarith [hs_cc.2, ht_bd, abs_nonneg (t - 1)]
        _ = R := by dsimp [R]; ring
    rw [Real.norm_eq_abs, abs_mul]
    have b1 : |s * ρ s| ≤ max Mρ 0 :=
      (Real.norm_eq_abs _ ▸ hMρ s hs_cc).trans (le_max_left _ _)
    have b2 : |deriv g (1 + s * (t - 1))| ≤ max Mdg 0 :=
      (Real.norm_eq_abs _ ▸ hMdg _ harg_cc).trans (le_max_left _ _)
    exact mul_le_mul b1 b2 (abs_nonneg _) (le_max_right _ _)
  · refine ae_of_all _ (fun s t _ => ?_)
    have hin : HasDerivAt (fun x : ℝ => 1 + s * (x - 1)) s t := by
      simpa using (((hasDerivAt_id' t).sub_const (1 : ℝ)).const_mul s).const_add (1 : ℝ)
    have hcomp := (HasDerivAt.comp t ((hg.differentiable (by simp) _).hasDerivAt) hin).const_mul (ρ s)
    exact hcomp.congr_deriv (by ring)

private lemma contDiff_nat_hadamardInt :
    ∀ (n : ℕ) {ρ g : ℝ → ℝ}, Continuous ρ → ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (n : ℕ∞) (hadamardInt ρ g)
  | 0, ρ, g, hρ, hg => contDiff_zero.mpr (continuous_hadamardInt hρ hg.continuous)
  | n + 1, ρ, g, hρ, hg => by
    change ContDiff ℝ ((n : WithTop ℕ∞) + 1) (hadamardInt ρ g)
    rw [contDiff_succ_iff_deriv]
    have hder : deriv (hadamardInt ρ g) = hadamardInt (fun s => s * ρ s) (deriv g) :=
      funext (fun t => (hasDerivAt_hadamardInt hρ hg t).deriv)
    refine ⟨fun t => (hasDerivAt_hadamardInt hρ hg t).differentiableAt,
      fun htop => by simp at htop, ?_⟩
    rw [hder]
    exact contDiff_nat_hadamardInt n (continuous_id.mul hρ) (contDiff_top_deriv hg)

/-- Global `C^∞` Hadamard factorization at `t = 1`: if `g ∈ C^∞(ℝ)` satisfies `g 1 = 0`, then
`g t = (t - 1) * q t` for a globally `C^∞(ℝ)` quotient `q` with `q 1 = deriv g 1` and
`deriv q 1 = (1 / 2) * deriv (deriv g) 1`. -/
lemma contDiff_hadamard_global {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg1 : g 1 = 0) :
    ∃ q : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
      q 1 = deriv g 1 ∧
      deriv q 1 = (1 / 2 : ℝ) * deriv (deriv g) 1 ∧
      ∀ t : ℝ, g t = (t - 1) * q t := by
  let q : ℝ → ℝ := hadamardInt (fun _ => 1) (deriv g)
  have hdg : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := contDiff_top_deriv hg
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_infty.mpr (fun n => contDiff_nat_hadamardInt n continuous_const hdg)
  have hq1 : q 1 = deriv g 1 := by
    dsimp [q, hadamardInt]
    simp
  have hdq1 : deriv q 1 = (1 / 2 : ℝ) * deriv (deriv g) 1 := by
    have hd := (hasDerivAt_hadamardInt (ρ := fun _ : ℝ => (1 : ℝ)) continuous_const hdg 1).deriv
    dsimp [q]
    rw [hd]
    dsimp [hadamardInt]
    simp only [sub_self, mul_zero, add_zero, mul_one]
    have hint : ∫ s in (0 : ℝ)..1, s * deriv (deriv g) 1 =
        ((1 / 2 : ℝ) * 1 ^ 2 - (1 / 2 : ℝ) * 0 ^ 2) * deriv (deriv g) 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun s : ℝ => ((1 / 2 : ℝ) * s ^ 2) * deriv (deriv g) 1)
        (f' := fun s : ℝ => s * deriv (deriv g) 1) zero_le_one
        (((continuous_const.mul (continuous_id.pow 2)).mul continuous_const).continuousOn)
        (fun s _ => by
          refine (((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const _).congr_deriv ?_
          ring)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
      simp [hftc]
    linarith
  refine ⟨q, hq_cd, hq1, hdq1, fun t => ?_⟩
  dsimp [q, hadamardInt]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => g (1 + s * (t - 1)))
    (f' := fun s : ℝ => (t - 1) * (1 * deriv g (1 + s * (t - 1))))
    (fun s _ => by
      have hin : HasDerivAt (fun u : ℝ => 1 + u * (t - 1)) (t - 1) s := by
        simpa using ((hasDerivAt_id' s).mul_const (t - 1)).const_add (1 : ℝ)
      exact (HasDerivAt.comp s ((hg.differentiable (by simp) _).hasDerivAt) hin).congr_deriv (by ring))
    ((continuous_const.mul (continuous_const.mul
      (hdg.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))))).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [one_mul, zero_mul, add_zero] at hftc ⊢
  have h1t : 1 + (t - 1) = t := by ring
  rw [h1t, hg1, sub_zero] at hftc
  exact hftc.symm

/-- Global uniform bound for any continuous planar function vanishing outside `{|y|² ≤ R}`. -/
lemma exists_bound_of_continuous_zero_outside {R : ℝ} (hR : 0 ≤ R) {f : Plane → ℝ}
    (hf : Continuous f) (hzero : ∀ y : Plane, R < y.1 ^ 2 + y.2 ^ 2 → f y = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Plane, |f y| ≤ B := by
  let rad : ℝ := Real.sqrt R + 1
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Plane) rad).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun y => ?_⟩
  by_cases hmem : y ∈ Metric.closedBall (0 : Plane) rad
  · exact (Real.norm_eq_abs _ ▸ hB₀ y hmem).trans (le_max_left _ _)
  · rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
      dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs,
      not_le, lt_max_iff] at hmem
    have hrad_pos : 0 < rad := by dsimp [rad]; positivity
    have hsq : R < y.1 ^ 2 + y.2 ^ 2 := by
      have hsqrt_sq : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR
      rcases hmem with h1 | h2
      · have h1sq : rad ^ 2 < y.1 ^ 2 := by
          nlinarith [h1, abs_nonneg y.1, sq_abs y.1]
        dsimp [rad] at h1sq
        nlinarith [Real.sqrt_nonneg R, sq_nonneg y.2, hsqrt_sq]
      · have h2sq : rad ^ 2 < y.2 ^ 2 := by
          nlinarith [h2, abs_nonneg y.2, sq_abs y.2]
        dsimp [rad] at h2sq
        nlinarith [Real.sqrt_nonneg R, sq_nonneg y.1, hsqrt_sq]
    rw [hzero y hsq, abs_zero]
    exact le_max_right _ _

/-- Global uniform bound for a function agreeing on `{|y|² < R}` with a globally continuous
function `g` and vanishing for `{|y|² ≥ R}`. -/
lemma exists_bound_of_piecewise_ball {R : ℝ} (_hR : 0 ≤ R) {f g : Plane → ℝ}
    (hg : Continuous g)
    (hle : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < R → |f y| ≤ |g y|)
    (hzero : ∀ y : Plane, R ≤ y.1 ^ 2 + y.2 ^ 2 → f y = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Plane, |f y| ≤ B := by
  let rad : ℝ := Real.sqrt R + 1
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Plane) rad).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun y => ?_⟩
  rcases lt_or_ge (y.1 ^ 2 + y.2 ^ 2) R with hlt | hge
  · have hmem : y ∈ Metric.closedBall (0 : Plane) rad := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
        dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |y.1| ≤ Real.sqrt R := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y.2])
      have h2 : |y.2| ≤ Real.sqrt R := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y.1])
      exact max_le (by dsimp [rad]; linarith) (by dsimp [rad]; linarith)
    exact (hle y hlt).trans ((Real.norm_eq_abs _ ▸ hB₀ y hmem).trans (le_max_left _ _))
  · rw [hzero y hge, abs_zero]
    exact le_max_right _ _

/-! ## 3. Universal Truncated Cutoff Templates (`truncEllWeight`, `truncEllDrift`) -/

def posPart (u : ℝ) : ℝ := max u 0

def posPartSq (u : ℝ) : ℝ := (max u 0) ^ 2

lemma continuous_posPart : Continuous posPart :=
  continuous_id.max continuous_const

lemma posPart_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : posPart u = 0 :=
  max_eq_right hu

lemma posPart_eq_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : posPart u = u :=
  max_eq_left hu

lemma posPartSq_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : posPartSq u = 0 := by
  unfold posPartSq; rw [max_eq_right hu]; ring

lemma posPartSq_eq_sq_of_nonneg {u : ℝ} (hu : 0 ≤ u) : posPartSq u = u ^ 2 := by
  unfold posPartSq; rw [max_eq_left hu]

lemma hasDerivAt_posPartSq (u : ℝ) : HasDerivAt posPartSq (2 * posPart u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : posPartSq =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with s hs
      exact posPartSq_eq_zero_of_nonpos (le_of_lt hs)
    rw [posPart_eq_zero_of_nonpos (le_of_lt hu), mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [posPart_eq_zero_of_nonpos le_rfl, mul_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (fun _ => by positivity) (fun x => ?_)
      (continuous_abs.tendsto 0 |>.trans (by simp))
    simp only [sub_zero, posPartSq_eq_zero_of_nonpos le_rfl, smul_zero, Real.norm_eq_abs]
    have h1 : 0 ≤ max x 0 := le_max_right x 0
    have h2 : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
    have hsq : |posPartSq x| ≤ |x| ^ 2 := by
      unfold posPartSq
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    by_cases hx : x = 0
    · simp [hx]
    · have habs_pos : 0 < |x| := abs_pos.mpr hx
      calc
        |x|⁻¹ * |posPartSq x| ≤ |x|⁻¹ * |x| ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg x))
        _ = |x| := by field_simp [ne_of_gt habs_pos]
  · have hev : posPartSq =ᶠ[𝓝 u] fun s => s ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with s hs
      exact posPartSq_eq_sq_of_nonneg (le_of_lt hs)
    rw [posPart_eq_self_of_nonneg (le_of_lt hu)]
    exact ((hasDerivAt_pow 2 u).congr_deriv (by ring)).congr_of_eventuallyEq hev

lemma contDiff_posPartSq : ContDiff ℝ 1 posPartSq := by
  rw [contDiff_one_iff_deriv]
  have hder : deriv posPartSq = fun u => 2 * posPart u :=
    funext (fun u => (hasDerivAt_posPartSq u).deriv)
  exact ⟨fun u => (hasDerivAt_posPartSq u).differentiableAt,
    by rw [hder]; exact continuous_const.mul continuous_posPart⟩

def ellCoord (R₁ R₂ : ℝ) (y : Plane) : Plane :=
  (y.1 ^ 2 * (1 / R₁) ^ 2, y.2 ^ 2 * (1 / R₂) ^ 2)

def ellSlack (R₁ R₂ : ℝ) (y : Plane) : ℝ :=
  1 - ((ellCoord R₁ R₂ y).1 + (ellCoord R₁ R₂ y).2)

lemma contDiff_ellCoord (R₁ R₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ellCoord R₁ R₂) :=
  ((contDiff_fst.pow 2).mul contDiff_const).prodMk ((contDiff_snd.pow 2).mul contDiff_const)

lemma contDiff_ellSlack (R₁ R₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ellSlack R₁ R₂) :=
  contDiff_const.sub
    ((contDiff_fst.comp (contDiff_ellCoord R₁ R₂)).add
      (contDiff_snd.comp (contDiff_ellCoord R₁ R₂)))

lemma normSq_le_of_ellSlack_nonneg {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) {y : Plane}
    (hue : 0 ≤ ellSlack R₁ R₂ y) :
    y.1 ^ 2 + y.2 ^ 2 ≤ R₁ ^ 2 + R₂ ^ 2 := by
  unfold ellSlack ellCoord at hue
  have h1 : y.1 ^ 2 * (1 / R₁) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y.2 * (1 / R₂))]
  have h2 : y.2 ^ 2 * (1 / R₂) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y.1 * (1 / R₁))]
  have hx1 : y.1 ^ 2 ≤ R₁ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg R₁)
    have hcancel : y.1 ^ 2 * (1 / R₁) ^ 2 * R₁ ^ 2 = y.1 ^ 2 := by
      field_simp [ne_of_gt hR₁]
    linarith
  have hx2 : y.2 ^ 2 ≤ R₂ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg R₂)
    have hcancel : y.2 ^ 2 * (1 / R₂) ^ 2 * R₂ ^ 2 = y.2 ^ 2 := by
      field_simp [ne_of_gt hR₂]
    linarith
  linarith

def truncEllWeight (R₁ R₂ : ℝ) (Φ : Plane → ℝ) (y : Plane) : ℝ :=
  posPartSq (ellSlack R₁ R₂ y) * Φ (ellCoord R₁ R₂ y)

def truncEllWeightD11 (R₁ R₂ : ℝ) (Φ Φx Φxx : Plane → ℝ) (y : Plane) : ℝ :=
  let p := ellCoord R₁ R₂ y
  let ue := ellSlack R₁ R₂ y
  if 0 < ue then
    (1 / R₁) ^ 2 *
      ((8 * p.1 - 4 * ue) * Φ p - 16 * p.1 * ue * Φx p + 2 * ue ^ 2 * (Φx p + 2 * p.1 * Φxx p))
  else 0

def truncEllWeightD22 (R₁ R₂ : ℝ) (Φ Φz Φzz : Plane → ℝ) (y : Plane) : ℝ :=
  let p := ellCoord R₁ R₂ y
  let ue := ellSlack R₁ R₂ y
  if 0 < ue then
    (1 / R₂) ^ 2 *
      ((8 * p.2 - 4 * ue) * Φ p - 16 * p.2 * ue * Φz p + 2 * ue ^ 2 * (Φz p + 2 * p.2 * Φzz p))
  else 0

lemma contDiff_truncEllWeight (R₁ R₂ : ℝ) {Φ : Plane → ℝ} (hΦ : ContDiff ℝ 1 Φ) :
    ContDiff ℝ 1 (truncEllWeight R₁ R₂ Φ) :=
  (contDiff_posPartSq.comp ((contDiff_ellSlack R₁ R₂).of_le (by simp))).mul
    (hΦ.comp ((contDiff_ellCoord R₁ R₂).of_le (by simp)))

lemma planeGrad_truncEllWeight (R₁ R₂ : ℝ) {Φ Φx Φz : Plane → ℝ}
    (hfderiv : ∀ p : Plane, HasFDerivAt Φ ((Φx p) • fst ℝ ℝ ℝ + (Φz p) • snd ℝ ℝ ℝ) p)
    (y : Plane) :
    planeGrad (truncEllWeight R₁ R₂ Φ) y =
      (2 * (1 / R₁) ^ 2 * y.1 * posPart (ellSlack R₁ R₂ y) *
         (-2 * Φ (ellCoord R₁ R₂ y) + ellSlack R₁ R₂ y * Φx (ellCoord R₁ R₂ y)),
       2 * (1 / R₂) ^ 2 * y.2 * posPart (ellSlack R₁ R₂ y) *
         (-2 * Φ (ellCoord R₁ R₂ y) + ellSlack R₁ R₂ y * Φz (ellCoord R₁ R₂ y))) := by
  set p := ellCoord R₁ R₂ y
  set ue := ellSlack R₁ R₂ y
  have h1 : HasFDerivAt (fun q : Plane => q.1 ^ 2 * (1 / R₁) ^ 2)
      ((2 * y.1 * (1 / R₁) ^ 2) • fst ℝ ℝ ℝ) y := by
    refine ((((fst ℝ ℝ ℝ).hasFDerivAt (x := y)).pow 2).mul_const ((1 / R₁) ^ 2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext (fun v => ?_)
    simp [smul_eq_mul]; ring
  have h2 : HasFDerivAt (fun q : Plane => q.2 ^ 2 * (1 / R₂) ^ 2)
      ((2 * y.2 * (1 / R₂) ^ 2) • snd ℝ ℝ ℝ) y := by
    refine ((((snd ℝ ℝ ℝ).hasFDerivAt (x := y)).pow 2).mul_const ((1 / R₂) ^ 2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext (fun v => ?_)
    simp [smul_eq_mul]; ring
  have hcoord : HasFDerivAt (ellCoord R₁ R₂)
      (((2 * y.1 * (1 / R₁) ^ 2) • fst ℝ ℝ ℝ).prod ((2 * y.2 * (1 / R₂) ^ 2) • snd ℝ ℝ ℝ)) y :=
    h1.prodMk h2
  have hslack : HasFDerivAt (ellSlack R₁ R₂)
      (-((2 * y.1 * (1 / R₁) ^ 2) • fst ℝ ℝ ℝ + (2 * y.2 * (1 / R₂) ^ 2) • snd ℝ ℝ ℝ)) y := by
    unfold ellSlack ellCoord
    exact ((hasFDerivAt_const (1 : ℝ) y).sub (h1.add h2)).congr_fderiv (by ext <;> simp)
  have hpos : HasFDerivAt (fun q : Plane => posPartSq (ellSlack R₁ R₂ q))
      ((2 * posPart ue) •
        (-((2 * y.1 * (1 / R₁) ^ 2) • fst ℝ ℝ ℝ + (2 * y.2 * (1 / R₂) ^ 2) • snd ℝ ℝ ℝ))) y := by
    simpa [Function.comp_def, ue] using
      HasDerivAt.comp_hasFDerivAt y (hasDerivAt_posPartSq (ellSlack R₁ R₂ y)) hslack
  have hΦcomp : HasFDerivAt (fun q : Plane => Φ (ellCoord R₁ R₂ q))
      (((Φx p) • fst ℝ ℝ ℝ + (Φz p) • snd ℝ ℝ ℝ).comp
        (((2 * y.1 * (1 / R₁) ^ 2) • fst ℝ ℝ ℝ).prod
          ((2 * y.2 * (1 / R₂) ^ 2) • snd ℝ ℝ ℝ))) y :=
    HasFDerivAt.comp y (hfderiv p) hcoord
  have htot : HasFDerivAt (truncEllWeight R₁ R₂ Φ) _ y := hpos.mul hΦcomp
  unfold planeGrad
  rw [htot.fderiv]
  rcases le_or_gt ue 0 with hue | hue
  · have hp0 : posPart ue = 0 := posPart_eq_zero_of_nonpos hue
    have hps0 : posPartSq ue = 0 := posPartSq_eq_zero_of_nonpos hue
    change (_ , _) = _
    dsimp only [p, ue] at hp0 hps0 ⊢
    ext <;> simp [hp0, hps0]
  · have hp1 : posPart ue = ue := posPart_eq_self_of_nonneg (le_of_lt hue)
    have hps1 : posPartSq ue = ue ^ 2 := posPartSq_eq_sq_of_nonneg (le_of_lt hue)
    ext <;> dsimp only [p, ue] at hp1 hps1 ⊢ <;>
      simp [hp1, hps1, smul_eq_mul] <;> ring

lemma hasDerivAt_truncEllWeight_d11 (R₁ R₂ : ℝ) {Φ Φx Φz Φxx : Plane → ℝ}
    (hfderiv : ∀ p : Plane, HasFDerivAt Φ ((Φx p) • fst ℝ ℝ ℝ + (Φz p) • snd ℝ ℝ ℝ) p)
    (hdx : ∀ x z : ℝ, HasDerivAt (fun s => Φ (s, z)) (Φx (x, z)) x)
    (hdxx : ∀ x z : ℝ, HasDerivAt (fun s => Φx (s, z)) (Φxx (x, z)) x)
    {y : Plane} (hne : ellSlack R₁ R₂ y ≠ 0) :
    HasDerivAt (fun s => (planeGrad (truncEllWeight R₁ R₂ Φ) (s, y.2)).1)
      (truncEllWeightD11 R₁ R₂ Φ Φx Φxx y) y.1 := by
  have hfun : (fun s : ℝ => (planeGrad (truncEllWeight R₁ R₂ Φ) (s, y.2)).1) =
      fun s => 2 * (1 / R₁) ^ 2 * s * posPart (ellSlack R₁ R₂ (s, y.2)) *
        (-2 * Φ (ellCoord R₁ R₂ (s, y.2)) +
          ellSlack R₁ R₂ (s, y.2) * Φx (ellCoord R₁ R₂ (s, y.2))) := by
    ext s; rw [planeGrad_truncEllWeight R₁ R₂ hfderiv (s, y.2)]
  rw [hfun]
  have hcont_sl : Continuous (fun s : ℝ => ellSlack R₁ R₂ (s, y.2)) :=
    (contDiff_ellSlack R₁ R₂).continuous.comp (Continuous.prodMk_left y.2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun s : ℝ => 2 * (1 / R₁) ^ 2 * s * posPart (ellSlack R₁ R₂ (s, y.2)) *
        (-2 * Φ (ellCoord R₁ R₂ (s, y.2)) +
          ellSlack R₁ R₂ (s, y.2) * Φx (ellCoord R₁ R₂ (s, y.2)))) =ᶠ[𝓝 y.1] fun _ => 0 := by
      filter_upwards [hcont_sl.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      rw [posPart_eq_zero_of_nonpos (le_of_lt hs)]; ring
    unfold truncEllWeightD11
    have hnot : ¬ (0 < ellSlack R₁ R₂ y) := not_lt.mpr (le_of_lt hlt)
    simp only [hnot, ↓reduceIte]
    exact (hasDerivAt_const y.1 (0 : ℝ)).congr_of_eventuallyEq hev
  · unfold truncEllWeightD11
    simp only [hgt, ↓reduceIte]
    set c1 : ℝ := (1 / R₁) ^ 2
    set z2 : ℝ := y.2 ^ 2 * (1 / R₂) ^ 2
    have hev : (fun s : ℝ => 2 * (1 / R₁) ^ 2 * s * posPart (ellSlack R₁ R₂ (s, y.2)) *
        (-2 * Φ (ellCoord R₁ R₂ (s, y.2)) +
          ellSlack R₁ R₂ (s, y.2) * Φx (ellCoord R₁ R₂ (s, y.2)))) =ᶠ[𝓝 y.1]
        fun s => (2 * c1 * s) * (1 - (s ^ 2 * c1 + z2)) *
          (-2 * Φ (s ^ 2 * c1, z2) + (1 - (s ^ 2 * c1 + z2)) * Φx (s ^ 2 * c1, z2)) := by
      filter_upwards [hcont_sl.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      have hp : posPart (ellSlack R₁ R₂ (s, y.2)) = ellSlack R₁ R₂ (s, y.2) :=
        posPart_eq_self_of_nonneg (le_of_lt hs)
      rw [hp]; dsimp [ellSlack, ellCoord, c1, z2]
    have hxh : HasDerivAt (fun s : ℝ => s ^ 2 * c1) (2 * y.1 * c1) y.1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 y.1).mul_const c1
    have hue_d : HasDerivAt (fun s : ℝ => 1 - (s ^ 2 * c1 + z2)) (-(2 * y.1 * c1)) y.1 := by
      simpa using (hxh.add_const z2).const_sub (1 : ℝ)
    have hΦ_d : HasDerivAt (fun s : ℝ => Φ (s ^ 2 * c1, z2))
        (Φx (y.1 ^ 2 * c1, z2) * (2 * y.1 * c1)) y.1 := by
      simpa [Function.comp_def] using HasDerivAt.comp y.1 (hdx (y.1 ^ 2 * c1) z2) hxh
    have hΦx_d : HasDerivAt (fun s : ℝ => Φx (s ^ 2 * c1, z2))
        (Φxx (y.1 ^ 2 * c1, z2) * (2 * y.1 * c1)) y.1 := by
      simpa [Function.comp_def] using HasDerivAt.comp y.1 (hdxx (y.1 ^ 2 * c1) z2) hxh
    have hlin_d : HasDerivAt (fun s : ℝ => 2 * c1 * s) (2 * c1) y.1 := by
      simpa using (hasDerivAt_id' y.1).const_mul (2 * c1)
    have hprod := (hlin_d.mul hue_d).mul ((hΦ_d.const_mul (-2)).add (hue_d.mul hΦx_d))
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq hev
    dsimp [ellCoord, ellSlack, c1, z2]
    ring

lemma hasDerivAt_truncEllWeight_d22 (R₁ R₂ : ℝ) {Φ Φx Φz Φzz : Plane → ℝ}
    (hfderiv : ∀ p : Plane, HasFDerivAt Φ ((Φx p) • fst ℝ ℝ ℝ + (Φz p) • snd ℝ ℝ ℝ) p)
    (hdz : ∀ x z : ℝ, HasDerivAt (fun s => Φ (x, s)) (Φz (x, z)) z)
    (hdzz : ∀ x z : ℝ, HasDerivAt (fun s => Φz (x, s)) (Φzz (x, z)) z)
    {y : Plane} (hne : ellSlack R₁ R₂ y ≠ 0) :
    HasDerivAt (fun s => (planeGrad (truncEllWeight R₁ R₂ Φ) (y.1, s)).2)
      (truncEllWeightD22 R₁ R₂ Φ Φz Φzz y) y.2 := by
  have hfun : (fun s : ℝ => (planeGrad (truncEllWeight R₁ R₂ Φ) (y.1, s)).2) =
      fun s => 2 * (1 / R₂) ^ 2 * s * posPart (ellSlack R₁ R₂ (y.1, s)) *
        (-2 * Φ (ellCoord R₁ R₂ (y.1, s)) +
          ellSlack R₁ R₂ (y.1, s) * Φz (ellCoord R₁ R₂ (y.1, s))) := by
    ext s; rw [planeGrad_truncEllWeight R₁ R₂ hfderiv (y.1, s)]
  rw [hfun]
  have hcont_sl : Continuous (fun s : ℝ => ellSlack R₁ R₂ (y.1, s)) :=
    (contDiff_ellSlack R₁ R₂).continuous.comp (Continuous.prodMk_right y.1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun s : ℝ => 2 * (1 / R₂) ^ 2 * s * posPart (ellSlack R₁ R₂ (y.1, s)) *
        (-2 * Φ (ellCoord R₁ R₂ (y.1, s)) +
          ellSlack R₁ R₂ (y.1, s) * Φz (ellCoord R₁ R₂ (y.1, s)))) =ᶠ[𝓝 y.2] fun _ => 0 := by
      filter_upwards [hcont_sl.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      rw [posPart_eq_zero_of_nonpos (le_of_lt hs)]; ring
    unfold truncEllWeightD22
    have hnot : ¬ (0 < ellSlack R₁ R₂ y) := not_lt.mpr (le_of_lt hlt)
    simp only [hnot, ↓reduceIte]
    exact (hasDerivAt_const y.2 (0 : ℝ)).congr_of_eventuallyEq hev
  · unfold truncEllWeightD22
    simp only [hgt, ↓reduceIte]
    set c2 : ℝ := (1 / R₂) ^ 2
    set x2 : ℝ := y.1 ^ 2 * (1 / R₁) ^ 2
    have hev : (fun s : ℝ => 2 * (1 / R₂) ^ 2 * s * posPart (ellSlack R₁ R₂ (y.1, s)) *
        (-2 * Φ (ellCoord R₁ R₂ (y.1, s)) +
          ellSlack R₁ R₂ (y.1, s) * Φz (ellCoord R₁ R₂ (y.1, s)))) =ᶠ[𝓝 y.2]
        fun s => (2 * c2 * s) * (1 - (x2 + s ^ 2 * c2)) *
          (-2 * Φ (x2, s ^ 2 * c2) + (1 - (x2 + s ^ 2 * c2)) * Φz (x2, s ^ 2 * c2)) := by
      filter_upwards [hcont_sl.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      have hp : posPart (ellSlack R₁ R₂ (y.1, s)) = ellSlack R₁ R₂ (y.1, s) :=
        posPart_eq_self_of_nonneg (le_of_lt hs)
      rw [hp]; dsimp [ellSlack, ellCoord, c2, x2]
    have hzh : HasDerivAt (fun s : ℝ => s ^ 2 * c2) (2 * y.2 * c2) y.2 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 y.2).mul_const c2
    have hue_d : HasDerivAt (fun s : ℝ => 1 - (x2 + s ^ 2 * c2)) (-(2 * y.2 * c2)) y.2 := by
      simpa using (hzh.const_add x2).const_sub (1 : ℝ)
    have hΦ_d : HasDerivAt (fun s : ℝ => Φ (x2, s ^ 2 * c2))
        (Φz (x2, y.2 ^ 2 * c2) * (2 * y.2 * c2)) y.2 := by
      simpa [Function.comp_def] using HasDerivAt.comp y.2 (hdz x2 (y.2 ^ 2 * c2)) hzh
    have hΦz_d : HasDerivAt (fun s : ℝ => Φz (x2, s ^ 2 * c2))
        (Φzz (x2, y.2 ^ 2 * c2) * (2 * y.2 * c2)) y.2 := by
      simpa [Function.comp_def] using HasDerivAt.comp y.2 (hdzz x2 (y.2 ^ 2 * c2)) hzh
    have hlin_d : HasDerivAt (fun s : ℝ => 2 * c2 * s) (2 * c2) y.2 := by
      simpa using (hasDerivAt_id' y.2).const_mul (2 * c2)
    have hprod := (hlin_d.mul hue_d).mul ((hΦ_d.const_mul (-2)).add (hue_d.mul hΦz_d))
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq hev
    dsimp [ellCoord, ellSlack, c2, x2]
    ring

def truncEllDrift1 (R₁ R₂ : ℝ) (Ψ : Plane → ℝ) (y : Plane) : ℝ :=
  y.1 * (1 / R₁) * posPart (ellSlack R₁ R₂ y) * Ψ (ellCoord R₁ R₂ y)

def truncEllDriftD1 (R₁ R₂ : ℝ) (Ψ Ψx : Plane → ℝ) (y : Plane) : ℝ :=
  let p := ellCoord R₁ R₂ y
  let ue := ellSlack R₁ R₂ y
  if 0 < ue then (1 / R₁) * ((-2 * p.1 + ue) * Ψ p + 2 * p.1 * ue * Ψx p) else 0

def truncEllDrift2 (R₁ R₂ : ℝ) (Ψ : Plane → ℝ) (y : Plane) : ℝ :=
  y.2 * (1 / R₂) * posPart (ellSlack R₁ R₂ y) * Ψ (ellCoord R₁ R₂ y)

def truncEllDriftD2 (R₁ R₂ : ℝ) (Ψ Ψz : Plane → ℝ) (y : Plane) : ℝ :=
  let p := ellCoord R₁ R₂ y
  let ue := ellSlack R₁ R₂ y
  if 0 < ue then (1 / R₂) * ((-2 * p.2 + ue) * Ψ p + 2 * p.2 * ue * Ψz p) else 0

lemma continuous_truncEllDrift1 (R₁ R₂ : ℝ) {Ψ : Plane → ℝ} (hΨ : Continuous Ψ) :
    Continuous (truncEllDrift1 R₁ R₂ Ψ) :=
  (((continuous_fst.mul continuous_const).mul
    (continuous_posPart.comp (contDiff_ellSlack R₁ R₂).continuous)).mul
    (hΨ.comp (contDiff_ellCoord R₁ R₂).continuous))

lemma continuous_truncEllDrift2 (R₁ R₂ : ℝ) {Ψ : Plane → ℝ} (hΨ : Continuous Ψ) :
    Continuous (truncEllDrift2 R₁ R₂ Ψ) :=
  (((continuous_snd.mul continuous_const).mul
    (continuous_posPart.comp (contDiff_ellSlack R₁ R₂).continuous)).mul
    (hΨ.comp (contDiff_ellCoord R₁ R₂).continuous))

lemma hasDerivAt_truncEllDrift1 (R₁ R₂ : ℝ) {Ψ Ψx : Plane → ℝ}
    (hdx : ∀ x z : ℝ, HasDerivAt (fun s => Ψ (s, z)) (Ψx (x, z)) x)
    {y : Plane} (hne : ellSlack R₁ R₂ y ≠ 0) :
    HasDerivAt (fun s => truncEllDrift1 R₁ R₂ Ψ (s, y.2))
      (truncEllDriftD1 R₁ R₂ Ψ Ψx y) y.1 := by
  have hcont_sl : Continuous (fun s : ℝ => ellSlack R₁ R₂ (s, y.2)) :=
    (contDiff_ellSlack R₁ R₂).continuous.comp (Continuous.prodMk_left y.2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun s : ℝ => truncEllDrift1 R₁ R₂ Ψ (s, y.2)) =ᶠ[𝓝 y.1] fun _ => 0 := by
      filter_upwards [hcont_sl.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      unfold truncEllDrift1; rw [posPart_eq_zero_of_nonpos (le_of_lt hs)]; ring
    unfold truncEllDriftD1
    have hnot : ¬ (0 < ellSlack R₁ R₂ y) := not_lt.mpr (le_of_lt hlt)
    simp only [hnot, ↓reduceIte]
    exact (hasDerivAt_const y.1 (0 : ℝ)).congr_of_eventuallyEq hev
  · unfold truncEllDriftD1; simp only [hgt, ↓reduceIte]
    set c1 : ℝ := (1 / R₁) ^ 2
    set z2 : ℝ := y.2 ^ 2 * (1 / R₂) ^ 2
    have hev : (fun s : ℝ => truncEllDrift1 R₁ R₂ Ψ (s, y.2)) =ᶠ[𝓝 y.1]
        fun s => (s * (1 / R₁)) * (1 - (s ^ 2 * c1 + z2)) * Ψ (s ^ 2 * c1, z2) := by
      filter_upwards [hcont_sl.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      unfold truncEllDrift1
      rw [posPart_eq_self_of_nonneg (le_of_lt hs)]
      dsimp [ellSlack, ellCoord, c1, z2]
    have hxh : HasDerivAt (fun s : ℝ => s ^ 2 * c1) (2 * y.1 * c1) y.1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 y.1).mul_const c1
    have hue_d : HasDerivAt (fun s : ℝ => 1 - (s ^ 2 * c1 + z2)) (-(2 * y.1 * c1)) y.1 := by
      simpa using (hxh.add_const z2).const_sub (1 : ℝ)
    have hΨ_d : HasDerivAt (fun s : ℝ => Ψ (s ^ 2 * c1, z2))
        (Ψx (y.1 ^ 2 * c1, z2) * (2 * y.1 * c1)) y.1 := by
      simpa [Function.comp_def] using HasDerivAt.comp y.1 (hdx (y.1 ^ 2 * c1) z2) hxh
    have hlin_d : HasDerivAt (fun s : ℝ => s * (1 / R₁)) (1 / R₁) y.1 := by
      simpa using (hasDerivAt_id' y.1).mul_const (1 / R₁)
    refine (((hlin_d.mul hue_d).mul hΨ_d).congr_deriv ?_).congr_of_eventuallyEq hev
    dsimp [ellCoord, ellSlack, c1, z2]
    ring

lemma hasDerivAt_truncEllDrift2 (R₁ R₂ : ℝ) {Ψ Ψz : Plane → ℝ}
    (hdz : ∀ x z : ℝ, HasDerivAt (fun s => Ψ (x, s)) (Ψz (x, z)) z)
    {y : Plane} (hne : ellSlack R₁ R₂ y ≠ 0) :
    HasDerivAt (fun s => truncEllDrift2 R₁ R₂ Ψ (y.1, s))
      (truncEllDriftD2 R₁ R₂ Ψ Ψz y) y.2 := by
  have hcont_sl : Continuous (fun s : ℝ => ellSlack R₁ R₂ (y.1, s)) :=
    (contDiff_ellSlack R₁ R₂).continuous.comp (Continuous.prodMk_right y.1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun s : ℝ => truncEllDrift2 R₁ R₂ Ψ (y.1, s)) =ᶠ[𝓝 y.2] fun _ => 0 := by
      filter_upwards [hcont_sl.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      unfold truncEllDrift2; rw [posPart_eq_zero_of_nonpos (le_of_lt hs)]; ring
    unfold truncEllDriftD2
    have hnot : ¬ (0 < ellSlack R₁ R₂ y) := not_lt.mpr (le_of_lt hlt)
    simp only [hnot, ↓reduceIte]
    exact (hasDerivAt_const y.2 (0 : ℝ)).congr_of_eventuallyEq hev
  · unfold truncEllDriftD2; simp only [hgt, ↓reduceIte]
    set c2 : ℝ := (1 / R₂) ^ 2
    set x2 : ℝ := y.1 ^ 2 * (1 / R₁) ^ 2
    have hev : (fun s : ℝ => truncEllDrift2 R₁ R₂ Ψ (y.1, s)) =ᶠ[𝓝 y.2]
        fun s => (s * (1 / R₂)) * (1 - (x2 + s ^ 2 * c2)) * Ψ (x2, s ^ 2 * c2) := by
      filter_upwards [hcont_sl.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      unfold truncEllDrift2
      rw [posPart_eq_self_of_nonneg (le_of_lt hs)]
      dsimp [ellSlack, ellCoord, c2, x2]
    have hzh : HasDerivAt (fun s : ℝ => s ^ 2 * c2) (2 * y.2 * c2) y.2 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 y.2).mul_const c2
    have hue_d : HasDerivAt (fun s : ℝ => 1 - (x2 + s ^ 2 * c2)) (-(2 * y.2 * c2)) y.2 := by
      simpa using (hzh.const_add x2).const_sub (1 : ℝ)
    have hΨ_d : HasDerivAt (fun s : ℝ => Ψ (x2, s ^ 2 * c2))
        (Ψz (x2, y.2 ^ 2 * c2) * (2 * y.2 * c2)) y.2 := by
      simpa [Function.comp_def] using HasDerivAt.comp y.2 (hdz x2 (y.2 ^ 2 * c2)) hzh
    have hlin_d : HasDerivAt (fun s : ℝ => s * (1 / R₂)) (1 / R₂) y.2 := by
      simpa using (hasDerivAt_id' y.2).mul_const (1 / R₂)
    refine (((hlin_d.mul hue_d).mul hΨ_d).congr_deriv ?_).congr_of_eventuallyEq hev
    dsimp [ellCoord, ellSlack, c2, x2]
    ring

/-! ## 4. Piecewise Disk Continuity, Bessel ODEs, and Global Hadamard Bessel Extensions -/

lemma continuous_if_normSq_lt_one {G : Plane → ℝ} (hG : Continuous G)
    (hbd : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 = 1 → G y = 0) :
    Continuous (fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < 1 then G y else 0) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hnorm_cont : Continuous (fun p : Plane => p.1 ^ 2 + p.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  rcases lt_trichotomy (y.1 ^ 2 + y.2 ^ 2) 1 with hlt | heq | hgt
  · have hev : (fun z : Plane => if z.1 ^ 2 + z.2 ^ 2 < 1 then G z else 0) =ᶠ[𝓝 y] G := by
      filter_upwards [hnorm_cont.continuousAt.eventually (Iio_mem_nhds hlt)] with z hz
      simp only [hz, ↓reduceIte]
    exact hG.continuousAt.congr hev.symm
  · have hnot1 : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_eq heq.symm)
    rw [ContinuousAt]
    simp only [hnot1, ↓reduceIte]
    have hG0 : G y = 0 := hbd y heq
    have hlim : Tendsto (fun z : Plane => |G z|) (𝓝 y) (𝓝 0) := by
      have ht := (hG.abs.continuousAt (x := y)).tendsto
      rwa [hG0, abs_zero] at ht
    rw [Metric.tendsto_nhds] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with z hz
    rw [Real.dist_eq, sub_zero, abs_abs] at hz
    rw [Real.dist_eq, sub_zero]
    split_ifs
    · exact hz
    · simpa using hε
  · have hnot1 : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hgt)
    have hev : (fun z : Plane => if z.1 ^ 2 + z.2 ^ 2 < 1 then G z else 0) =ᶠ[𝓝 y]
        fun _ => (0 : ℝ) := by
      filter_upwards [hnorm_cont.continuousAt.eventually (Ioi_mem_nhds hgt)] with z hz
      have hnz : ¬ (z.1 ^ 2 + z.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hz)
      simp only [hnz, ↓reduceIte]
    rw [ContinuousAt]
    simp only [hnot1, ↓reduceIte]
    exact tendsto_const_nhds.congr' hev.symm

lemma aestronglyMeasurable_if_normSq_lt {R : ℝ} {G : Plane → ℝ} (hG : Continuous G) :
    AEStronglyMeasurable (fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < R then G y else 0) volume := by
  have hm_set : MeasurableSet {y : Plane | y.1 ^ 2 + y.2 ^ 2 < R} :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const |>.measurableSet
  exact (Measurable.ite hm_set hG.measurable measurable_const).aestronglyMeasurable

lemma aestronglyMeasurable_if_ellSlack_pos (R₁ R₂ : ℝ) {G : Plane → ℝ} (hG : Continuous G) :
    AEStronglyMeasurable (fun y : Plane => if 0 < ellSlack R₁ R₂ y then G y else 0) volume := by
  have hm_set : MeasurableSet {y : Plane | 0 < ellSlack R₁ R₂ y} :=
    isOpen_lt continuous_const (contDiff_ellSlack R₁ R₂).continuous |>.measurableSet
  exact (Measurable.ite hm_set hG.measurable measurable_const).aestronglyMeasurable

def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_right ht1, max_eq_right ht0]

/-- Exact Bessel second-order ODE for `abDen`: `4 t D''(t) + 4 D'(t) + j_{0,1}² D(t) = 0`. -/
lemma abDen_ode (t : ℝ) :
    4 * t * deriv (deriv abDen) t + 4 * deriv abDen t + firstZeroBesselJ0 ^ 2 * abDen t = 0 := by
  set c0 : ℝ := (firstZeroBesselJ0 / 2) ^ 2
  have hfn : deriv abDen = fun s : ℝ => -c0 * besselReducedSeries 1 (c0 * s) :=
    funext deriv_abDen_eq
  have hd2 : HasDerivAt (deriv abDen)
      (-c0 * (deriv (besselReducedSeries 1) (c0 * t) * c0)) t := by
    rw [hfn]
    have hin : HasDerivAt (fun s : ℝ => c0 * s) c0 t := by
      simpa using (hasDerivAt_id' t).const_mul c0
    exact (((contDiff_besselReducedSeries 1).differentiable (by simp) _).hasDerivAt.comp
      t hin).const_mul (-c0)
  have hm := deriv_besselReducedSeries_one_mul (c0 * t)
  rw [hd2.deriv, deriv_abDen_eq]
  unfold abDen
  dsimp [c0] at hm ⊢
  linear_combination -firstZeroBesselJ0 ^ 2 * hm

/-- Exact Bessel second-order ODE for `abNum`: `4 t N''(t) + 8 N'(t) + j_{1,1}² N(t) = 0`. -/
lemma abNum_ode (t : ℝ) :
    4 * t * deriv (deriv abNum) t + 8 * deriv abNum t + firstZeroBesselJ1 ^ 2 * abNum t = 0 := by
  set c1 : ℝ := (firstZeroBesselJ1 / 2) ^ 2
  have hfn : deriv abNum = fun s : ℝ =>
      ((firstZeroBesselJ1 / 2) * c1) * deriv (besselReducedSeries 1) (c1 * s) := by
    ext s; rw [deriv_abNum_eq]
  have hd2 : HasDerivAt (deriv abNum)
      (((firstZeroBesselJ1 / 2) * c1) *
        (deriv (deriv (besselReducedSeries 1)) (c1 * t) * c1)) t := by
    rw [hfn]
    have hin : HasDerivAt (fun s : ℝ => c1 * s) c1 t := by
      simpa using (hasDerivAt_id' t).const_mul c1
    exact ((((contDiff_top_deriv (contDiff_besselReducedSeries 1))).differentiable
      (by simp) _).hasDerivAt.comp t hin).const_mul ((firstZeroBesselJ1 / 2) * c1)
  have hode := second_deriv_besselReducedSeries_one_ode (c1 * t)
  rw [hd2.deriv, deriv_abNum_eq]
  unfold abNum
  dsimp [c1] at hode ⊢
  linear_combination (firstZeroBesselJ1 ^ 3 / 2) * hode

lemma hasDerivAt_besselP {t : ℝ} (ht : t < 1) :
    HasDerivAt besselP (besselPD1 t) t := by
  unfold besselP besselPD1
  have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
  have hγ : abLimitGamma ≠ 0 := ne_of_gt abLimitGamma_pos
  have hdN := (contDiff_abNum.differentiable (by simp) t).hasDerivAt
  have hdD := ((contDiff_abDen.differentiable (by simp) t).hasDerivAt).const_mul abLimitGamma
  refine (hdN.div hdD (mul_ne_zero hγ hD)).congr_deriv ?_
  field_simp [hγ, hD]

lemma hasDerivAt_besselPD1 {t : ℝ} (ht : t < 1) :
    HasDerivAt besselPD1 (besselPD2 t) t := by
  unfold besselPD1 besselPD2
  have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
  have hγ : abLimitGamma ≠ 0 := ne_of_gt abLimitGamma_pos
  have hdN := (contDiff_abNum.differentiable (by simp) t).hasDerivAt
  have hdN2 := ((contDiff_top_deriv contDiff_abNum).differentiable (by simp) t).hasDerivAt
  have hdD := (contDiff_abDen.differentiable (by simp) t).hasDerivAt
  have hdD2 := ((contDiff_top_deriv contDiff_abDen).differentiable (by simp) t).hasDerivAt
  have hnum := (hdN2.mul hdD).sub (hdN.mul hdD2)
  have hden := (hdD.pow 2).const_mul abLimitGamma
  refine (hnum.div hden (mul_ne_zero hγ (pow_ne_zero 2 hD))).congr_deriv ?_
  dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp [hγ, hD]; ring

lemma hasDerivAt_besselU0 {t : ℝ} (ht : t < 1) :
    HasDerivAt besselU0 (besselU0D1 t) t := by
  have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
  have hev : besselU0 =ᶠ[𝓝 t]
      fun s : ℝ => (1 - s * (besselP s) ^ 2) * (deriv abDen s / abDen s) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs' : s < 1 := hs
    have hu : 1 - s ≠ 0 := ne_of_gt (by linarith)
    unfold besselU0 besselK0 besselHw0 besselF
    field_simp [hu]
  have hp := hasDerivAt_besselP ht
  have hg : HasDerivAt (fun s : ℝ => 1 - s * (besselP s) ^ 2)
      (-(besselP t) ^ 2 - 2 * t * besselP t * besselPD1 t) t := by
    have h1 := ((hasDerivAt_id' t).mul (hp.pow 2)).const_sub (1 : ℝ)
    change HasDerivAt (fun s : ℝ => 1 - s * (besselP s) ^ 2) _ t at h1
    exact h1.congr_deriv (by dsimp only [Pi.pow_apply]; ring)
  have hdD := (contDiff_abDen.differentiable (by simp) t).hasDerivAt
  have hdD2 := ((contDiff_top_deriv contDiff_abDen).differentiable (by simp) t).hasDerivAt
  have hq : HasDerivAt (fun s : ℝ => deriv abDen s / abDen s)
      ((deriv (deriv abDen) t * abDen t - (deriv abDen t) ^ 2) / (abDen t) ^ 2) t :=
    (hdD2.div hdD hD).congr_deriv (by ring)
  have hmul : HasDerivAt (fun s : ℝ => (1 - s * (besselP s) ^ 2) * (deriv abDen s / abDen s))
      (besselU0D1 t) t :=
    (hg.mul hq).congr_deriv (by unfold besselU0D1; ring)
  exact hmul.congr_of_eventuallyEq hev

lemma besselHw0_pos {t : ℝ} (ht : t < 1) : 0 < besselHw0 t := by
  unfold besselHw0
  have hu : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
  refine div_pos ?_ hu
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hnp : t * (besselP t) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht0) (sq_nonneg _)
    linarith
  · have hrad : t * (besselP t) ^ 2 = abRadSq t := by
      unfold abRadSq abProfile besselP
      simp only [ht, ↓reduceIte]
      have hγ : abLimitGamma ≠ 0 := ne_of_gt abLimitGamma_pos
      have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
      field_simp [hγ, hD]
    rw [hrad]
    linarith [abRadSq_lt_one ht0 ht]

/-- Quotient Bessel ODE for `besselP`:
`t p''(t) + 2 (t D'(t) / D(t) + 1) p'(t) + (D'(t) / D(t) + Δ / 4) p(t) = 0` for all `t < 1`. -/
lemma besselP_ode {t : ℝ} (ht : t < 1) :
    t * besselPD2 t + 2 * (t * (deriv abDen t / abDen t) + 1) * besselPD1 t +
      (deriv abDen t / abDen t + ppwDelta / 4) * besselP t = 0 := by
  have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
  have hγ : abLimitGamma ≠ 0 := ne_of_gt abLimitGamma_pos
  have hodeD := abDen_ode t
  have hodeN := abNum_ode t
  unfold besselP besselPD1 besselPD2 ppwDelta
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
    (mul_ne_zero hγ (pow_ne_zero 3 hD)))
  simp only [mul_zero]
  field_simp [hγ, hD]
  linear_combination (abDen t) ^ 2 * hodeN - abNum t * abDen t * hodeD

/-- Isotropic (`h = 0`) Barta identity on `{t < 1}`:
`besselW0 t = j_{0,1}² (1 - t p²) + (2 g' + 2 t g'') + (4 u₀ + 4 t u₀') + 4 t K₀² / H_{w₀}`. -/
lemma besselW0_eq_isotropic_barta {t : ℝ} (ht : t < 1) :
    besselW0 t =
      firstZeroBesselJ0 ^ 2 * ((1 - t) ^ 2 * besselHw0 t) +
      (2 * besselGp t + 2 * t * besselGpp t) +
      (4 * besselU0 t + 4 * t * besselU0D1 t) +
      4 * t * (besselK0 t) ^ 2 / besselHw0 t := by
  have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
  have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
  have hHw : besselHw0 t ≠ 0 := ne_of_gt (besselHw0_pos ht)
  have hodeD := abDen_ode t
  have hodeP := besselP_ode ht
  have hK : 4 * t * (besselK0 t) ^ 2 / besselHw0 t =
      4 * t * (1 - t * (besselP t) ^ 2) * (deriv abDen t / abDen t) ^ 2 := by
    unfold besselK0
    have h1 : 4 * t * (besselHw0 t * besselF t) ^ 2 / besselHw0 t =
        4 * t * besselHw0 t * (besselF t) ^ 2 := by
      field_simp [hHw]
    rw [h1]
    unfold besselHw0 besselF
    field_simp [hu, hD]
  rw [hK]
  have hw : (1 - t) ^ 2 * besselHw0 t = 1 - t * (besselP t) ^ 2 := by
    unfold besselHw0; field_simp [hu]
  have hu0 : besselU0 t = (1 - t * (besselP t) ^ 2) * (deriv abDen t / abDen t) := by
    unfold besselU0 besselK0 besselHw0 besselF; field_simp [hu]
  rw [hw, hu0]
  unfold besselW0 besselGp besselGpp besselU0D1
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  field_simp [hD]
  have hodeP' : (abDen t) ^ 2 *
      (t * besselPD2 t + 2 * (t * (deriv abDen t / abDen t) + 1) * besselPD1 t +
        (deriv abDen t / abDen t + ppwDelta / 4) * besselP t) = 0 := by
    rw [hodeP, mul_zero]
  have hP_poly : 4 * t * besselP t * (abDen t) ^ 2 * t * besselPD2 t +
      8 * t * besselP t * abDen t * (t * deriv abDen t + abDen t) * besselPD1 t +
      t * (besselP t) ^ 2 * abDen t * (4 * deriv abDen t + ppwDelta * abDen t) = 0 := by
    have heq : 4 * t * besselP t * ((abDen t) ^ 2 *
        (t * besselPD2 t + 2 * (t * (deriv abDen t / abDen t) + 1) * besselPD1 t +
          (deriv abDen t / abDen t + ppwDelta / 4) * besselP t)) =
      4 * t * besselP t * (abDen t) ^ 2 * t * besselPD2 t +
        8 * t * besselP t * abDen t * (t * deriv abDen t + abDen t) * besselPD1 t +
        t * (besselP t) ^ 2 * abDen t * (4 * deriv abDen t + ppwDelta * abDen t) := by
      field_simp [hD]; ring
    rw [← heq, hodeP', mul_zero]
  linear_combination hP_poly - (1 - t * (besselP t) ^ 2) * abDen t * hodeD

/-- Miracle ODE collapse for the 5-term Bessel source in `regime1S1` across all `t < 1`:
`W_{1,rad} - Δ p² + 2 g'' + 4 u₀' + 4 K₀² / H_{w₀} = 4 p p' + 4 (1 - t) H_{w₀} V_{0,aniso,u}`. -/
lemma regime1S1_bessel_eq {t : ℝ} (ht : t < 1) :
    besselW1Rad t - ppwDelta * (besselP t) ^ 2 + 2 * besselGpp t +
      4 * besselU0D1 t + 4 * (besselK0 t) ^ 2 / besselHw0 t =
    4 * besselP t * besselPD1 t + 4 * (1 - t) * besselHw0 t * besselV0AnisoU t := by
  have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
  have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
  have hHw : besselHw0 t ≠ 0 := ne_of_gt (besselHw0_pos ht)
  have hodeP := besselP_ode ht
  have hK : 4 * (besselK0 t) ^ 2 / besselHw0 t =
      4 * (1 - t * (besselP t) ^ 2) * (deriv abDen t / abDen t) ^ 2 := by
    unfold besselK0
    have h1 : 4 * (besselHw0 t * besselF t) ^ 2 / besselHw0 t =
        4 * besselHw0 t * (besselF t) ^ 2 := by
      field_simp [hHw]
    rw [h1]; unfold besselHw0 besselF; field_simp [hu, hD]
  have hV : 4 * (1 - t) * besselHw0 t * besselV0AnisoU t =
      4 * (1 - t * (besselP t) ^ 2) * (deriv (deriv abDen) t / abDen t) := by
    unfold besselHw0 besselV0AnisoU; field_simp [hu]
  rw [hK, hV]
  unfold besselW1Rad besselGpp besselU0D1
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  have hP_poly : 4 * besselP t * (abDen t) ^ 2 * t * besselPD2 t +
      8 * besselP t * abDen t * (t * deriv abDen t + abDen t) * besselPD1 t +
      (besselP t) ^ 2 * abDen t * (4 * deriv abDen t + ppwDelta * abDen t) = 0 := by
    have heq : 4 * besselP t * (abDen t) ^ 2 *
        (t * besselPD2 t + 2 * (t * (deriv abDen t / abDen t) + 1) * besselPD1 t +
          (deriv abDen t / abDen t + ppwDelta / 4) * besselP t) =
      4 * besselP t * (abDen t) ^ 2 * t * besselPD2 t +
        8 * besselP t * abDen t * (t * deriv abDen t + abDen t) * besselPD1 t +
        (besselP t) ^ 2 * abDen t * (4 * deriv abDen t + ppwDelta * abDen t) := by
      field_simp [hD]; ring
    rw [← heq, hodeP, mul_zero]
  field_simp [hD]
  linear_combination -hP_poly

/-- Logarithmic Bessel derivative identity `(1 - t) F'(t) - F(t) = -2 F(t) + (1 - t) V₀ - F(t)²`. -/
lemma hasDerivAt_mul_besselF {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ => (1 - s) * besselF s)
      (-2 * besselF t + (1 - t) * besselV0AnisoU t - (besselF t) ^ 2) t := by
  have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
  have hdD := (contDiff_abDen.differentiable (by simp) t).hasDerivAt
  have hdD2 := ((contDiff_top_deriv contDiff_abDen).differentiable (by simp) t).hasDerivAt
  have hu : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
    have h1 := ((hasDerivAt_id' t).const_sub (1 : ℝ)).pow 2
    change HasDerivAt (fun s : ℝ => (1 - s) ^ 2) _ t at h1
    exact h1.congr_deriv (by ring)
  have hq : HasDerivAt (fun s : ℝ => deriv abDen s / abDen s)
      ((deriv (deriv abDen) t * abDen t - (deriv abDen t) ^ 2) / (abDen t) ^ 2) t :=
    (hdD2.div hdD hD).congr_deriv (by ring)
  have heq : (fun s : ℝ => (1 - s) * besselF s) =
      fun s => (1 - s) ^ 2 * (deriv abDen s / abDen s) := by
    ext s; unfold besselF; ring
  rw [heq]
  refine (hu.mul hq).congr_deriv ?_
  unfold besselF besselV0AnisoU
  field_simp [hD]; ring

/-! ## 5. `besselBaseW` and Global Continuous Clamped Bessel Extensions -/

def besselBaseW (y : Plane) : ℝ :=
  1 - abRadSq (y.1 ^ 2 + y.2 ^ 2)

def besselBaseWD11 (y : Plane) : ℝ :=
  let t := y.1 ^ 2 + y.2 ^ 2
  if t < 1 then 2 * besselGp t + 4 * y.1 ^ 2 * besselGpp t else 0

def besselBaseWD22 (y : Plane) : ℝ :=
  let t := y.1 ^ 2 + y.2 ^ 2
  if t < 1 then 2 * besselGp t + 4 * y.2 ^ 2 * besselGpp t else 0

lemma contDiff_besselBaseW : ContDiff ℝ 1 besselBaseW := by
  unfold besselBaseW
  exact contDiff_const.sub (contDiff_abRadSq.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))

lemma besselBaseW_nonneg (y : Plane) : 0 ≤ besselBaseW y := by
  unfold besselBaseW
  have hb := (abRadSq_bounds (by positivity : 0 ≤ y.1 ^ 2 + y.2 ^ 2)).2
  linarith

lemma besselBaseW_eq_zero_of_ge_one {y : Plane} (ht : 1 ≤ y.1 ^ 2 + y.2 ^ 2) :
    besselBaseW y = 0 := by
  unfold besselBaseW; rw [abRadSq_eq_one_of_ge_one ht, sub_self]

lemma besselBaseW_eq_of_lt_one {y : Plane} (ht : y.1 ^ 2 + y.2 ^ 2 < 1) :
    besselBaseW y = (1 - (y.1 ^ 2 + y.2 ^ 2)) ^ 2 * besselHw0 (y.1 ^ 2 + y.2 ^ 2) := by
  set t := y.1 ^ 2 + y.2 ^ 2
  have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
  have hγ : abLimitGamma ≠ 0 := ne_of_gt abLimitGamma_pos
  have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
  unfold besselBaseW abRadSq abProfile besselHw0 besselP
  change 1 - t * (if t < 1 then abNum t / abDen t else abLimitGamma / Real.sqrt t) ^ 2 /
      abLimitGamma ^ 2 =
    (1 - t) ^ 2 * ((1 - t * (abNum t / (abLimitGamma * abDen t)) ^ 2) / (1 - t) ^ 2)
  simp only [ht, ↓reduceIte]
  field_simp [hu, hγ, hD]

lemma planeGrad_besselBaseW_of_ne_one {y : Plane} (hne : y.1 ^ 2 + y.2 ^ 2 ≠ 1) :
    planeGrad besselBaseW y =
      if y.1 ^ 2 + y.2 ^ 2 < 1 then
        (2 * y.1 * besselGp (y.1 ^ 2 + y.2 ^ 2), 2 * y.2 * besselGp (y.1 ^ 2 + y.2 ^ 2))
      else (0, 0) := by
  have hnorm_cont : Continuous (fun p : Plane => p.1 ^ 2 + p.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hev : besselBaseW =ᶠ[𝓝 y]
        fun p : Plane => 1 - (p.1 ^ 2 + p.2 ^ 2) * (besselP (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
      filter_upwards [hnorm_cont.continuousAt.eventually (Iio_mem_nhds hlt)] with p hp
      have hγ : abLimitGamma ≠ 0 := ne_of_gt abLimitGamma_pos
      unfold besselBaseW abRadSq abProfile besselP
      simp only [hp, ↓reduceIte]
      field_simp [hγ]
    have hrad : HasDerivAt (fun s : ℝ => 1 - s * (besselP s) ^ 2)
        (besselGp (y.1 ^ 2 + y.2 ^ 2)) (y.1 ^ 2 + y.2 ^ 2) := by
      have hp := hasDerivAt_besselP hlt
      have h1 := ((hasDerivAt_id' _).mul (hp.pow 2)).const_sub (1 : ℝ)
      change HasDerivAt (fun s : ℝ => 1 - s * (besselP s) ^ 2) _ _ at h1
      exact h1.congr_deriv (by unfold besselGp; dsimp only [Pi.pow_apply]; ring)
    have hcomp := HasDerivAt.comp_hasFDerivAt y hrad (hasFDerivAt_normSq2 y)
    change HasFDerivAt (fun p : Plane => 1 - (p.1 ^ 2 + p.2 ^ 2) * (besselP (p.1 ^ 2 + p.2 ^ 2)) ^ 2) _ y at hcomp
    have hfd : HasFDerivAt besselBaseW _ y := hcomp.congr_of_eventuallyEq hev
    unfold planeGrad
    rw [hfd.fderiv]
    ext <;> simp [smul_eq_mul] <;> ring
  · have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hgt)
    simp only [hnot, ↓reduceIte]
    have hev : besselBaseW =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hnorm_cont.continuousAt.eventually (Ioi_mem_nhds hgt)] with p hp
      exact besselBaseW_eq_zero_of_ge_one (le_of_lt hp)
    have hfd : HasFDerivAt besselBaseW (0 : Plane →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev
    unfold planeGrad
    rw [hfd.fderiv]
    simp

lemma hasDerivAt_besselBaseW_d11 {y : Plane} (hne : y.1 ^ 2 + y.2 ^ 2 ≠ 1) :
    HasDerivAt (fun s => (planeGrad besselBaseW (s, y.2)).1) (besselBaseWD11 y) y.1 := by
  have hcont_t : Continuous (fun s : ℝ => s ^ 2 + y.2 ^ 2) :=
    (continuous_id.pow 2).add continuous_const
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · unfold besselBaseWD11; simp only [hlt, ↓reduceIte]
    have hev : (fun s : ℝ => (planeGrad besselBaseW (s, y.2)).1) =ᶠ[𝓝 y.1]
        fun s => 2 * s * besselGp (s ^ 2 + y.2 ^ 2) := by
      filter_upwards [hcont_t.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      have hs' : s ^ 2 + y.2 ^ 2 < 1 := hs
      rw [planeGrad_besselBaseW_of_ne_one (ne_of_lt hs')]
      simp only [hs', ↓reduceIte]
    have hgp_d : HasDerivAt besselGp (besselGpp (y.1 ^ 2 + y.2 ^ 2)) (y.1 ^ 2 + y.2 ^ 2) := by
      unfold besselGp besselGpp
      have hp := hasDerivAt_besselP hlt
      have hpd := hasDerivAt_besselPD1 hlt
      have h1 := (hp.pow 2).neg
      have h2 := (((hasDerivAt_id' _).const_mul 2).mul hp).mul hpd
      change HasDerivAt (fun t => -(besselP t) ^ 2 - 2 * t * besselP t * besselPD1 t) _ _
      exact (h1.sub h2).congr_deriv (by dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]; ring)
    have ht_d : HasDerivAt (fun s : ℝ => s ^ 2 + y.2 ^ 2) (2 * y.1) y.1 := by
      simpa using (hasDerivAt_pow 2 y.1).add_const (y.2 ^ 2)
    have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 y.1 := by
      simpa using (hasDerivAt_id' y.1).const_mul 2
    have hcomp := HasDerivAt.comp y.1 hgp_d ht_d
    change HasDerivAt (fun s : ℝ => besselGp (s ^ 2 + y.2 ^ 2)) _ y.1 at hcomp
    have hmul : HasDerivAt (fun s : ℝ => (2 * s) * besselGp (s ^ 2 + y.2 ^ 2)) _ y.1 :=
      hlin.mul hcomp
    exact (hmul.congr_deriv (by ring)).congr_of_eventuallyEq hev
  · have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hgt)
    unfold besselBaseWD11; simp only [hnot, ↓reduceIte]
    have hev : (fun s : ℝ => (planeGrad besselBaseW (s, y.2)).1) =ᶠ[𝓝 y.1] fun _ => 0 := by
      filter_upwards [hcont_t.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      have hs' : 1 < s ^ 2 + y.2 ^ 2 := hs
      have hns : ¬ (s ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hs')
      rw [planeGrad_besselBaseW_of_ne_one (ne_of_gt hs')]
      simp only [hns, ↓reduceIte]
    exact (hasDerivAt_const y.1 (0 : ℝ)).congr_of_eventuallyEq hev

lemma hasDerivAt_besselBaseW_d22 {y : Plane} (hne : y.1 ^ 2 + y.2 ^ 2 ≠ 1) :
    HasDerivAt (fun s => (planeGrad besselBaseW (y.1, s)).2) (besselBaseWD22 y) y.2 := by
  have hcont_t : Continuous (fun s : ℝ => y.1 ^ 2 + s ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · unfold besselBaseWD22; simp only [hlt, ↓reduceIte]
    have hev : (fun s : ℝ => (planeGrad besselBaseW (y.1, s)).2) =ᶠ[𝓝 y.2]
        fun s => 2 * s * besselGp (y.1 ^ 2 + s ^ 2) := by
      filter_upwards [hcont_t.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      have hs' : y.1 ^ 2 + s ^ 2 < 1 := hs
      rw [planeGrad_besselBaseW_of_ne_one (ne_of_lt hs')]
      simp only [hs', ↓reduceIte]
    have hgp_d : HasDerivAt besselGp (besselGpp (y.1 ^ 2 + y.2 ^ 2)) (y.1 ^ 2 + y.2 ^ 2) := by
      unfold besselGp besselGpp
      have hp := hasDerivAt_besselP hlt
      have hpd := hasDerivAt_besselPD1 hlt
      have h1 := (hp.pow 2).neg
      have h2 := (((hasDerivAt_id' _).const_mul 2).mul hp).mul hpd
      change HasDerivAt (fun t => -(besselP t) ^ 2 - 2 * t * besselP t * besselPD1 t) _ _
      exact (h1.sub h2).congr_deriv (by dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]; ring)
    have ht_d : HasDerivAt (fun s : ℝ => y.1 ^ 2 + s ^ 2) (2 * y.2) y.2 := by
      simpa using (hasDerivAt_pow 2 y.2).const_add (y.1 ^ 2)
    have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 y.2 := by
      simpa using (hasDerivAt_id' y.2).const_mul 2
    have hcomp := HasDerivAt.comp y.2 hgp_d ht_d
    change HasDerivAt (fun s : ℝ => besselGp (y.1 ^ 2 + s ^ 2)) _ y.2 at hcomp
    have hmul : HasDerivAt (fun s : ℝ => (2 * s) * besselGp (y.1 ^ 2 + s ^ 2)) _ y.2 :=
      hlin.mul hcomp
    exact (hmul.congr_deriv (by ring)).congr_of_eventuallyEq hev
  · have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hgt)
    unfold besselBaseWD22; simp only [hnot, ↓reduceIte]
    have hev : (fun s : ℝ => (planeGrad besselBaseW (y.1, s)).2) =ᶠ[𝓝 y.2] fun _ => 0 := by
      filter_upwards [hcont_t.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      have hs' : 1 < y.1 ^ 2 + s ^ 2 := hs
      have hns : ¬ (y.1 ^ 2 + s ^ 2 < 1) := not_lt.mpr (le_of_lt hs')
      rw [planeGrad_besselBaseW_of_ne_one (ne_of_gt hs')]
      simp only [hns, ↓reduceIte]
    exact (hasDerivAt_const y.2 (0 : ℝ)).congr_of_eventuallyEq hev

/-- Packaged globally continuous radial extensions on `ℝ` agreeing on `[0, 1)` with all Bessel
quotients (`besselGp`, `besselGpp`, `besselHw0`, `besselF`, `besselV0AnisoU`, `besselK0`,
`besselU0D1`) and Slab-0 radial profiles (`regime1KB sl`, `deriv (regime1B sl)`). -/
structure ClampedBesselPack (sl : Regime1SlabData) where
  gp_c : ℝ → ℝ
  gpp_c : ℝ → ℝ
  Hw0_c : ℝ → ℝ
  F_c : ℝ → ℝ
  V0_c : ℝ → ℝ
  K0_c : ℝ → ℝ
  U0D1_c : ℝ → ℝ
  KB_c : ℝ → ℝ
  Bd_c : ℝ → ℝ
  cont_gp : Continuous gp_c
  cont_gpp : Continuous gpp_c
  cont_Hw0 : Continuous Hw0_c
  cont_F : Continuous F_c
  cont_V0 : Continuous V0_c
  cont_K0 : Continuous K0_c
  cont_U0D1 : Continuous U0D1_c
  cont_KB : Continuous KB_c
  cont_Bd : Continuous Bd_c
  eq_on : ∀ t ∈ Ico (0 : ℝ) 1,
    gp_c t = besselGp t ∧
    gpp_c t = besselGpp t ∧
    Hw0_c t = besselHw0 t ∧
    F_c t = besselF t ∧
    V0_c t = besselV0AnisoU t ∧
    K0_c t = besselK0 t ∧
    U0D1_c t = besselU0D1 t ∧
    KB_c t = regime1KB sl t ∧
    Bd_c t = deriv (regime1B sl) t
  hasDerivAt_B : ∀ t < (1 : ℝ), HasDerivAt (regime1B sl) (deriv (regime1B sl) t) t

lemma exists_clampedBesselPack (sl : Regime1SlabData) : Nonempty (ClampedBesselPack sl) := by
  obtain ⟨N_t, hN_cd, hN1, hdN1, hN_eq⟩ := contDiff_hadamard_global contDiff_abNum abNum_one
  obtain ⟨D_t, hD_cd, hD1, hdD1, hD_eq⟩ := contDiff_hadamard_global contDiff_abDen abDen_one
  have hγ : abLimitGamma ≠ 0 := ne_of_gt abLimitGamma_pos
  have hD_ne_le : ∀ t ≤ (1 : ℝ), D_t t ≠ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [hD1]; exact deriv_abDen_one_ne_zero
    · intro h0
      have hab : abDen t = 0 := by rw [hD_eq t, h0, mul_zero]
      exact ne_of_gt (abDen_pos_of_lt_one hlt) hab
  have hN1_eq : N_t 1 = abLimitGamma * D_t 1 := by
    rw [hN1, hD1, ← deriv_abNum_div_deriv_abDen_one]
    exact (div_mul_cancel₀ _ deriv_abDen_one_ne_zero).symm
  have hdN1_val : deriv N_t 1 = -abLimitGamma * D_t 1 := by
    rw [hdN1, second_deriv_abNum_one, ← hN1, hN1_eq]; ring
  have hdD1_val : deriv D_t 1 = -(1 / 2 : ℝ) * D_t 1 := by
    rw [hdD1, second_deriv_abDen_one, ← hD1]; ring
  -- Numerator of `1 - t * p(t)²`
  let num_g : ℝ → ℝ := fun t => abLimitGamma ^ 2 * (D_t t) ^ 2 - t * (N_t t) ^ 2
  have hng_cd : ContDiff ℝ (⊤ : ℕ∞) num_g :=
    (contDiff_const.mul (hD_cd.pow 2)).sub (contDiff_id.mul (hN_cd.pow 2))
  have hng1 : num_g 1 = 0 := by dsimp [num_g]; rw [hN1_eq]; ring
  have hdng : ∀ t : ℝ, HasDerivAt num_g
      (2 * abLimitGamma ^ 2 * D_t t * deriv D_t t -
        (N_t t) ^ 2 - 2 * t * N_t t * deriv N_t t) t := by
    intro t
    have h1 := ((hD_cd.differentiable (by simp) t).hasDerivAt.pow 2).const_mul (abLimitGamma ^ 2)
    have h2 := (hasDerivAt_id' t).mul ((hN_cd.differentiable (by simp) t).hasDerivAt.pow 2)
    change HasDerivAt num_g _ t
    exact (h1.sub h2).congr_deriv (by dsimp only [Pi.pow_apply]; ring)
  have hdng1 : deriv num_g 1 = 0 := by
    rw [(hdng 1).deriv, hN1_eq, hdN1_val, hdD1_val]; ring
  obtain ⟨g1_t, hg1_cd, hg1_1, _, hg1_eq⟩ := contDiff_hadamard_global hng_cd hng1
  have hg1_zero : g1_t 1 = 0 := by rw [hg1_1, hdng1]
  obtain ⟨rw_t, hrw_cd, _, _, hrw_eq⟩ := contDiff_hadamard_global hg1_cd hg1_zero
  -- Smooth rational representations on `{t ≤ 1}`
  let p_r : ℝ → ℝ := fun t => N_t t / (abLimitGamma * D_t t)
  let pd1_r : ℝ → ℝ := fun t =>
    (deriv N_t t * D_t t - N_t t * deriv D_t t) / (abLimitGamma * (D_t t) ^ 2)
  let pd2_r : ℝ → ℝ := fun t =>
    ((deriv (deriv N_t) t * D_t t - N_t t * deriv (deriv D_t) t) * D_t t -
      2 * (deriv N_t t * D_t t - N_t t * deriv D_t t) * deriv D_t t) /
      (abLimitGamma * (D_t t) ^ 3)
  let gp_r : ℝ → ℝ := fun t => -(p_r t) ^ 2 - 2 * t * p_r t * pd1_r t
  let gpp_r : ℝ → ℝ := fun t => -4 * p_r t * pd1_r t - 2 * t * ((pd1_r t) ^ 2 + p_r t * pd2_r t)
  let Hw0_r : ℝ → ℝ := fun t => rw_t t / (abLimitGamma ^ 2 * (D_t t) ^ 2)
  let F_r : ℝ → ℝ := fun t => -deriv abDen t / D_t t
  let V0_r : ℝ → ℝ := fun t => -deriv (deriv abDen) t / D_t t
  let K0_r : ℝ → ℝ := fun t => Hw0_r t * F_r t
  let K0d_r : ℝ → ℝ := fun t =>
    ((deriv rw_t t * D_t t - 2 * rw_t t * deriv D_t t) / (abLimitGamma ^ 2 * (D_t t) ^ 3)) * F_r t +
      Hw0_r t * ((-deriv (deriv abDen) t * D_t t + deriv abDen t * deriv D_t t) / (D_t t) ^ 2)
  let U0D1_s : ℝ → ℝ := fun t => -K0_r t + (1 - t) * K0d_r t
  -- Numerator `num_B` of `γ² D_t(t)³ * regime1B sl t`
  let S1w1_s : ℝ → ℝ := fun t =>
    (-(6 * (-2 * (1 - t) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t +
          (1 - t) ^ 2 * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t) +
        2 * t * (2 * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t -
          4 * (1 - t) * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t +
          (1 - t) ^ 2 * poly1DD2 sl.cP1Num (sl.cP1Den : ℝ) t)) * D_t t +
      4 * deriv abDen t * ((1 - 3 * t) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t +
        t * (1 - t) * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t))
  let num_B : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) *
      (4 * N_t t * (deriv N_t t * D_t t - N_t t * deriv D_t t) -
        4 * (1 - t) * rw_t t * deriv (deriv abDen) t +
        abLimitGamma ^ 2 * (D_t t) ^ 2 * S1w1_s t) -
      abLimitGamma ^ 2 * (D_t t) ^ 3 * (2 * regime1A sl t + t * regime1AD1 sl t) +
      2 * t * abLimitGamma ^ 2 * (D_t t) ^ 2 * deriv abDen t * regime1PA sl t
  have hPA_cd : ContDiff ℝ (⊤ : ℕ∞) (regime1PA sl) :=
    contDiff_const.add ((contDiff_const.sub contDiff_id).mul (contDiff_poly1DP _ _))
  have hPAD1_cd : ContDiff ℝ (⊤ : ℕ∞) (regime1PAD1 sl) :=
    (contDiff_poly1DP _ _).neg.add ((contDiff_const.sub contDiff_id).mul (contDiff_poly1DD1 _ _))
  have hA_cd : ContDiff ℝ (⊤ : ℕ∞) (regime1A sl) :=
    (contDiff_const.sub contDiff_id).mul hPA_cd
  have hAD1_cd : ContDiff ℝ (⊤ : ℕ∞) (regime1AD1 sl) :=
    hPA_cd.neg.add ((contDiff_const.sub contDiff_id).mul hPAD1_cd)
  have hS1w1_cd : ContDiff ℝ (⊤ : ℕ∞) S1w1_s := by
    dsimp only [S1w1_s]
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
    have hp1 := contDiff_poly1DP sl.cP1Num (sl.cP1Den : ℝ)
    have hp1d := contDiff_poly1DD1 sl.cP1Num (sl.cP1Den : ℝ)
    have hp1dd := contDiff_poly1DD2 sl.cP1Num (sl.cP1Den : ℝ)
    have hg1d : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => -2 * (1 - t) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t +
          (1 - t) ^ 2 * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t) :=
      ((contDiff_const.mul hu).mul hp1).add ((hu.pow 2).mul hp1d)
    have hg1dd : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => 2 * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t -
          4 * (1 - t) * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t +
          (1 - t) ^ 2 * poly1DD2 sl.cP1Num (sl.cP1Den : ℝ) t) :=
      ((contDiff_const.mul hp1).sub ((contDiff_const.mul hu).mul hp1d)).add
        ((hu.pow 2).mul hp1dd)
    have hj1t : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => (1 - 3 * t) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t +
          t * (1 - t) * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t) :=
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul hp1).add
        ((contDiff_id.mul hu).mul hp1d)
    exact (((contDiff_const.mul hg1d).add ((contDiff_const.mul contDiff_id).mul hg1dd)).neg.mul hD_cd).add
      ((contDiff_const.mul (contDiff_top_deriv contDiff_abDen)).mul hj1t)
  have hnumB_cd : ContDiff ℝ (⊤ : ℕ∞) num_B := by
    dsimp only [num_B]
    exact ((contDiff_const.mul
      ((((contDiff_const.mul hN_cd).mul
          (((contDiff_top_deriv hN_cd).mul hD_cd).sub (hN_cd.mul (contDiff_top_deriv hD_cd)))).sub
        (((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul hrw_cd).mul
          (contDiff_top_deriv (contDiff_top_deriv contDiff_abDen)))).add
        ((contDiff_const.mul (hD_cd.pow 2)).mul hS1w1_cd))).sub
      ((contDiff_const.mul (hD_cd.pow 3)).mul
        ((contDiff_const.mul hA_cd).add (contDiff_id.mul hAD1_cd)))).add
      (((((contDiff_const.mul contDiff_id).mul contDiff_const).mul (hD_cd.pow 2)).mul
        (contDiff_top_deriv contDiff_abDen)).mul hPA_cd)
  have hnumB_1 : num_B 1 = 0 := by
    dsimp only [num_B, S1w1_s, regime1A, regime1AD1, regime1PA, regime1PAConst]
    rw [hN1_eq, hdN1_val, hdD1_val, ← hD1]
    ring
  obtain ⟨qnb_r, hqnb_cd, _, _, hqnb_eq⟩ := contDiff_hadamard_global hnumB_cd hnumB_1
  let KB_r : ℝ → ℝ := fun t => -qnb_r t / (abLimitGamma ^ 2 * (D_t t) ^ 3)
  let B_r : ℝ → ℝ := fun t => (1 - t) * KB_r t
  let Bd_r : ℝ → ℝ := fun t =>
    -KB_r t + (1 - t) *
      ((-deriv qnb_r t * D_t t + 3 * qnb_r t * deriv D_t t) /
        (abLimitGamma ^ 2 * (D_t t) ^ 4))
  -- Exact agreement of smooth rational formulas with Bessel quotients on ALL `t < 1`
  have hp_eq : ∀ t < (1 : ℝ), p_r t = besselP t := by
    intro t ht
    have htm1 : t - 1 ≠ 0 := ne_of_lt (by linarith)
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [p_r]; unfold besselP; rw [hN_eq t, hD_eq t]
    field_simp [hγ, htm1, hDt]
  have hpd1_has : ∀ t < (1 : ℝ), HasDerivAt p_r (pd1_r t) t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [p_r, pd1_r]
    have hdN := (hN_cd.differentiable (by simp) t).hasDerivAt
    have hdD := ((hD_cd.differentiable (by simp) t).hasDerivAt).const_mul abLimitGamma
    refine (hdN.div hdD (mul_ne_zero hγ hDt)).congr_deriv ?_
    field_simp [hγ, hDt]
  have hpd1_eq : ∀ t < (1 : ℝ), pd1_r t = besselPD1 t := by
    intro t ht
    have hev : p_r =ᶠ[𝓝 t] besselP := by
      filter_upwards [Iio_mem_nhds ht] with s hs; exact hp_eq s hs
    exact (hpd1_has t ht).unique ((hasDerivAt_besselP ht).congr_of_eventuallyEq hev)
  have hpd2_has : ∀ t < (1 : ℝ), HasDerivAt pd1_r (pd2_r t) t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [pd1_r, pd2_r]
    have hdN := (hN_cd.differentiable (by simp) t).hasDerivAt
    have hdN2 := ((contDiff_top_deriv hN_cd).differentiable (by simp) t).hasDerivAt
    have hdD := (hD_cd.differentiable (by simp) t).hasDerivAt
    have hdD2 := ((contDiff_top_deriv hD_cd).differentiable (by simp) t).hasDerivAt
    refine (((hdN2.mul hdD).sub (hdN.mul hdD2)).div
      ((hdD.pow 2).const_mul abLimitGamma)
      (mul_ne_zero hγ (pow_ne_zero 2 hDt))).congr_deriv ?_
    dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp [hγ, hDt]; ring
  have hpd2_eq : ∀ t < (1 : ℝ), pd2_r t = besselPD2 t := by
    intro t ht
    have hev : pd1_r =ᶠ[𝓝 t] besselPD1 := by
      filter_upwards [Iio_mem_nhds ht] with s hs; exact hpd1_eq s hs
    exact (hpd2_has t ht).unique ((hasDerivAt_besselPD1 ht).congr_of_eventuallyEq hev)
  have hHw0_eq : ∀ t < (1 : ℝ), Hw0_r t = besselHw0 t := by
    intro t ht
    have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    have hng : num_g t = (1 - t) ^ 2 * rw_t t := by
      rw [hg1_eq t, hrw_eq t]; ring
    unfold besselHw0; rw [← hp_eq t ht]; dsimp [Hw0_r, p_r]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu)
      (mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 2 hDt)))
    have h1 : (1 - t) ^ 2 * (abLimitGamma ^ 2 * D_t t ^ 2) *
        (rw_t t / (abLimitGamma ^ 2 * D_t t ^ 2)) = (1 - t) ^ 2 * rw_t t := by
      field_simp [hγ, hDt]
    have h2 : (1 - t) ^ 2 * (abLimitGamma ^ 2 * D_t t ^ 2) *
        ((1 - t * (N_t t / (abLimitGamma * D_t t)) ^ 2) / (1 - t) ^ 2) = num_g t := by
      dsimp [num_g]; field_simp [hu, hγ, hDt]
    rw [h1, h2, hng]
  have hF_eq : ∀ t < (1 : ℝ), F_r t = besselF t := by
    intro t ht
    have htm1 : t - 1 ≠ 0 := ne_of_lt (by linarith)
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [F_r]; unfold besselF; rw [hD_eq t]
    field_simp [htm1, hDt]; ring
  have hV0_eq : ∀ t < (1 : ℝ), V0_r t = besselV0AnisoU t := by
    intro t ht
    have htm1 : t - 1 ≠ 0 := ne_of_lt (by linarith)
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [V0_r]; unfold besselV0AnisoU; rw [hD_eq t]
    field_simp [htm1, hDt]; ring
  have hK0_eq : ∀ t < (1 : ℝ), K0_r t = besselK0 t := by
    intro t ht; dsimp [K0_r]; unfold besselK0; rw [hHw0_eq t ht, hF_eq t ht]
  have hU0D1_eq : ∀ t < (1 : ℝ), U0D1_s t = besselU0D1 t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    have hHw_d : HasDerivAt Hw0_r
        ((deriv rw_t t * D_t t - 2 * rw_t t * deriv D_t t) /
          (abLimitGamma ^ 2 * (D_t t) ^ 3)) t := by
      dsimp [Hw0_r]
      have hdrw := (hrw_cd.differentiable (by simp) t).hasDerivAt
      have hdD := (hD_cd.differentiable (by simp) t).hasDerivAt
      refine (hdrw.div ((hdD.pow 2).const_mul (abLimitGamma ^ 2))
        (mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 2 hDt))).congr_deriv ?_
      dsimp only [Pi.pow_apply]
      field_simp [hγ, hDt]; ring
    have hF_d : HasDerivAt F_r
        ((-deriv (deriv abDen) t * D_t t + deriv abDen t * deriv D_t t) / (D_t t) ^ 2) t := by
      dsimp [F_r]
      have hdD1' := ((contDiff_top_deriv contDiff_abDen).differentiable (by simp) t).hasDerivAt.neg
      have hdDt := (hD_cd.differentiable (by simp) t).hasDerivAt
      exact (hdD1'.div hdDt hDt).congr_deriv (by dsimp only [Pi.neg_apply]; ring)
    have hK0_d : HasDerivAt K0_r (K0d_r t) t := hHw_d.mul hF_d
    have hu_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hU0_r_d : HasDerivAt (fun s : ℝ => (1 - s) * K0_r s) (U0D1_s t) t := by
      have hm := hu_d.mul hK0_d
      change HasDerivAt (fun s : ℝ => (1 - s) * K0_r s) _ t at hm
      exact hm.congr_deriv (by dsimp [U0D1_s]; ring)
    have hev : (fun s : ℝ => (1 - s) * K0_r s) =ᶠ[𝓝 t] besselU0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      unfold besselU0; rw [hK0_eq s hs]
    exact hU0_r_d.unique ((hasDerivAt_besselU0 ht).congr_of_eventuallyEq hev)
  have hB_eq : ∀ t < (1 : ℝ), B_r t = regime1B sl t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    unfold regime1B regime1S1
    have hmir := regime1S1_bessel_eq ht
    dsimp only at hmir ⊢
    have hsplit : besselW1Rad t - ppwDelta * besselP t ^ 2 + 2 * besselGpp t +
        4 * besselU0D1 t + 4 * besselK0 t ^ 2 / besselHw0 t +
        (-(6 * (-2 * (1 - t) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t +
            (1 - t) ^ 2 * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t) +
          2 * t * (2 * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t -
            4 * (1 - t) * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t +
            (1 - t) ^ 2 * poly1DD2 sl.cP1Num (sl.cP1Den : ℝ) t)) -
          4 * besselF t * ((1 - 3 * t) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t +
            t * (1 - t) * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t)) =
      4 * besselP t * besselPD1 t + 4 * (1 - t) * besselHw0 t * besselV0AnisoU t +
        S1w1_s t / D_t t := by
      rw [hmir, ← hF_eq t ht]
      dsimp [S1w1_s, F_r]
      field_simp [hDt]; ring
    rw [hsplit, ← hp_eq t ht, ← hpd1_eq t ht, ← hHw0_eq t ht, ← hV0_eq t ht, ← hF_eq t ht]
    dsimp [B_r, KB_r, p_r, pd1_r, Hw0_r, V0_r, F_r]
    have hnum_eq : -(1 - t) * qnb_r t = num_B t := by rw [hqnb_eq t]; ring
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 3 hDt))
    have hl : abLimitGamma ^ 2 * D_t t ^ 3 * ((1 - t) * (-qnb_r t / (abLimitGamma ^ 2 * D_t t ^ 3))) =
        -(1 - t) * qnb_r t := by
      field_simp [hγ, hDt]
    rw [hl, hnum_eq]
    dsimp [num_B]
    field_simp [hγ, hDt]; ring
  have hKB_eq : ∀ t < (1 : ℝ), KB_r t = regime1KB sl t := by
    intro t ht
    have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
    unfold regime1KB; rw [← hB_eq t ht]; dsimp [B_r]; field_simp [hu]
  have hB_deriv : ∀ t < (1 : ℝ), HasDerivAt (regime1B sl) (Bd_r t) t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    have hKB_d : HasDerivAt KB_r
        ((-deriv qnb_r t * D_t t + 3 * qnb_r t * deriv D_t t) /
          (abLimitGamma ^ 2 * (D_t t) ^ 4)) t := by
      dsimp [KB_r]
      have hdq := (hqnb_cd.differentiable (by simp) t).hasDerivAt.neg
      have hdD := (hD_cd.differentiable (by simp) t).hasDerivAt
      refine (hdq.div ((hdD.pow 3).const_mul (abLimitGamma ^ 2))
        (mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 3 hDt))).congr_deriv ?_
      dsimp only [Pi.neg_apply, Pi.pow_apply]
      field_simp [hγ, hDt]; ring
    have hu_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hBr_d : HasDerivAt B_r (Bd_r t) t := by
      have hm := hu_d.mul hKB_d
      change HasDerivAt B_r _ t at hm
      exact hm.congr_deriv (by dsimp [Bd_r]; ring)
    have hev : B_r =ᶠ[𝓝 t] regime1B sl := by
      filter_upwards [Iio_mem_nhds ht] with s hs; exact hB_eq s hs
    exact hBr_d.congr_of_eventuallyEq hev.symm
  -- Compose with `clamp01` so every function is globally `Continuous : ℝ → ℝ`!
  have hD_cc : ∀ t ∈ Icc (0 : ℝ) 1, D_t t ≠ 0 := fun t ht => hD_ne_le t ht.2
  have hc_Ddiv : ∀ {f : ℝ → ℝ} (k : ℕ), Continuous f →
      Continuous (fun t => f (clamp01 t) / (D_t (clamp01 t)) ^ k) := by
    intro f k hf
    exact (hf.comp continuous_clamp01).div
      ((hD_cd.continuous.comp continuous_clamp01).pow k)
      (fun t => pow_ne_zero k (hD_cc _ (clamp01_mem_Icc t)))
  have hc_gdiv : ∀ {f : ℝ → ℝ} (m k : ℕ), Continuous f →
      Continuous (fun t => f (clamp01 t) / (abLimitGamma ^ m * (D_t (clamp01 t)) ^ k)) := by
    intro f m k hf
    exact (hf.comp continuous_clamp01).div
      (continuous_const.mul ((hD_cd.continuous.comp continuous_clamp01).pow k))
      (fun t => mul_ne_zero (pow_ne_zero m hγ) (pow_ne_zero k (hD_cc _ (clamp01_mem_Icc t))))
  have hc_p : Continuous (fun t => p_r (clamp01 t)) := by
    simpa [p_r] using hc_gdiv 1 1 hN_cd.continuous
  have hc_pd1' : Continuous (fun t => pd1_r (clamp01 t)) := by
    simpa [pd1_r] using hc_gdiv 1 2
      (((contDiff_top_deriv hN_cd).continuous.mul hD_cd.continuous).sub
        (hN_cd.continuous.mul (contDiff_top_deriv hD_cd).continuous))
  have hc_pd2' : Continuous (fun t => pd2_r (clamp01 t)) := by
    have hn1 := ((contDiff_top_deriv (contDiff_top_deriv hN_cd)).continuous.mul hD_cd.continuous).sub
      (hN_cd.continuous.mul (contDiff_top_deriv (contDiff_top_deriv hD_cd)).continuous)
    have hn2 := ((contDiff_top_deriv hN_cd).continuous.mul hD_cd.continuous).sub
      (hN_cd.continuous.mul (contDiff_top_deriv hD_cd).continuous)
    simpa [pd2_r] using hc_gdiv 1 3
      ((hn1.mul hD_cd.continuous).sub ((continuous_const.mul hn2).mul (contDiff_top_deriv hD_cd).continuous))
  have hc_gp : Continuous (fun t => gp_r (clamp01 t)) := by
    dsimp [gp_r]
    exact (hc_p.pow 2).neg.sub (((continuous_const.mul continuous_clamp01).mul hc_p).mul hc_pd1')
  have hc_gpp : Continuous (fun t => gpp_r (clamp01 t)) := by
    dsimp [gpp_r]
    exact ((continuous_const.mul hc_p).mul hc_pd1').sub
      ((continuous_const.mul continuous_clamp01).mul ((hc_pd1'.pow 2).add (hc_p.mul hc_pd2')))
  have hc_Hw0 : Continuous (fun t => Hw0_r (clamp01 t)) := hc_gdiv 2 2 hrw_cd.continuous
  have hc_F : Continuous (fun t => F_r (clamp01 t)) := by
    simpa [F_r] using hc_Ddiv 1 (contDiff_top_deriv contDiff_abDen).continuous.neg
  have hc_V0 : Continuous (fun t => V0_r (clamp01 t)) := by
    simpa [V0_r] using hc_Ddiv 1
      (contDiff_top_deriv (contDiff_top_deriv contDiff_abDen)).continuous.neg
  have hc_K0 : Continuous (fun t => K0_r (clamp01 t)) := hc_Hw0.mul hc_F
  have hc_K0d : Continuous (fun t => K0d_r (clamp01 t)) := by
    dsimp [K0d_r]
    have hHwd := hc_gdiv 2 3
      (((contDiff_top_deriv hrw_cd).continuous.mul hD_cd.continuous).sub
        (((continuous_const (y := (2 : ℝ))).mul hrw_cd.continuous).mul
          (contDiff_top_deriv hD_cd).continuous))
    have hFd := hc_Ddiv 2
      (((contDiff_top_deriv (contDiff_top_deriv contDiff_abDen)).continuous.neg.mul hD_cd.continuous).add
        ((contDiff_top_deriv contDiff_abDen).continuous.mul (contDiff_top_deriv hD_cd).continuous))
    exact (hHwd.mul hc_F).add (hc_Hw0.mul hFd)
  have hc_U0D1 : Continuous (fun t => U0D1_s (clamp01 t)) := by
    dsimp [U0D1_s]
    exact hc_K0.neg.add (((continuous_const (y := (1 : ℝ))).sub continuous_clamp01).mul hc_K0d)
  have hc_KB : Continuous (fun t => KB_r (clamp01 t)) := by
    simpa [KB_r] using hc_gdiv 2 3 hqnb_cd.continuous.neg
  have hc_Bd : Continuous (fun t => Bd_r (clamp01 t)) := by
    dsimp [Bd_r]
    have hKBd := hc_gdiv 2 4
      (((contDiff_top_deriv hqnb_cd).continuous.neg.mul hD_cd.continuous).add
        (((continuous_const (y := (3 : ℝ))).mul hqnb_cd.continuous).mul
          (contDiff_top_deriv hD_cd).continuous))
    exact hc_KB.neg.add (((continuous_const (y := (1 : ℝ))).sub continuous_clamp01).mul hKBd)
  refine ⟨{
    gp_c := fun t => gp_r (clamp01 t)
    gpp_c := fun t => gpp_r (clamp01 t)
    Hw0_c := fun t => Hw0_r (clamp01 t)
    F_c := fun t => F_r (clamp01 t)
    V0_c := fun t => V0_r (clamp01 t)
    K0_c := fun t => K0_r (clamp01 t)
    U0D1_c := fun t => U0D1_s (clamp01 t)
    KB_c := fun t => KB_r (clamp01 t)
    Bd_c := fun t => Bd_r (clamp01 t)
    cont_gp := hc_gp
    cont_gpp := hc_gpp
    cont_Hw0 := hc_Hw0
    cont_F := hc_F
    cont_V0 := hc_V0
    cont_K0 := hc_K0
    cont_U0D1 := hc_U0D1
    cont_KB := hc_KB
    cont_Bd := hc_Bd
    eq_on := fun t ht => by
      have hc : clamp01 t = t := clamp01_eq_self ht.1 (le_of_lt ht.2)
      rw [hc]
      refine ⟨?_, ?_, hHw0_eq t ht.2, hF_eq t ht.2, hV0_eq t ht.2,
        hK0_eq t ht.2, hU0D1_eq t ht.2, hKB_eq t ht.2, (hB_deriv t ht.2).deriv.symm⟩
      · dsimp [gp_r]; unfold besselGp; rw [hp_eq t ht.2, hpd1_eq t ht.2]
      · dsimp [gpp_r]; unfold besselGpp; rw [hp_eq t ht.2, hpd1_eq t ht.2, hpd2_eq t ht.2]
    hasDerivAt_B := fun t ht => by
      have hd := hB_deriv t ht
      rwa [← hd.deriv] at hd
  }⟩

end

end TruthMines.PPWEigenvalueSumConjecture
