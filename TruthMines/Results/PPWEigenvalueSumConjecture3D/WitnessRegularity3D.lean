module

public import TruthMines.Results.PPWEigenvalueSumConjecture3D.CertificateData3D

/-!
# 3D Witness Regularity, Truncated Ellipsoid Templates, and Hadamard Spherical-Bessel Extensions

Provides the exact 1D and 3D polynomial derivative identities (`poly1DP3`, `poly3DP`),
compactly supported `C¹` / continuous cutoff templates (`truncEllWeightSqPiece3`,
`truncEllWeightCubePiece3`, `truncEllDrift1Piece3`, `truncEllDrift2Piece3`, `mkBallDriftPiece3`),
global `C^∞` Hadamard factorizations at `t = 1`, and 3D spherical-Bessel ODE identities required
to construct `AnisotropicBartaWitness3` across all 73 regions of `ThreeDimPPWBartaCoverHolds`.
-/


@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped BigOperators Real
open TruthMines.DirichletEigenvalueRatioBounds
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.PPWEigenvalueSumConjecture3D

noncomputable section

/-! ## 1. 1D and 3D Polynomial Calculus (`poly1DP3`, `poly3DP`) -/

def linProj3_1 : Space3 →L[ℝ] ℝ := fst ℝ ℝ (ℝ × ℝ)
def linProj3_2 : Space3 →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
def linProj3_3 : Space3 →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))

lemma contDiff_poly1DP3 (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly1DP3 cs denom) := by
  unfold poly1DP3
  exact ContDiff.sum (fun k _ => contDiff_const.mul (contDiff_id.pow k))

lemma contDiff_poly1DD1_3 (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly1DD1_3 cs denom) := by
  unfold poly1DD1_3
  refine ContDiff.sum (fun k _ => ?_)
  by_cases hk : k = 0
  · simp [hk]; exact contDiff_const
  · simp [hk]; exact contDiff_const.mul (contDiff_id.pow (k - 1))

lemma contDiff_poly1DD2_3 (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly1DD2_3 cs denom) := by
  unfold poly1DD2_3
  refine ContDiff.sum (fun k _ => ?_)
  by_cases hk : k ≤ 1
  · simp [hk]; exact contDiff_const
  · simp [hk]; exact contDiff_const.mul (contDiff_id.pow (k - 2))

private lemma hasDerivAt_finset_sum3 {ι : Type*} (u : Finset ι)
    (A : ι → ℝ → ℝ) (A' : ι → ℝ) (x : ℝ)
    (h : ∀ i ∈ u, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun s : ℝ => ∑ i ∈ u, A i s) (∑ i ∈ u, A' i) x := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall (fun _ => rfl))

lemma hasDerivAt_poly1DP3 (cs : Array ℤ) (denom t : ℝ) :
    HasDerivAt (poly1DP3 cs denom) (poly1DD1_3 cs denom t) t := by
  unfold poly1DP3 poly1DD1_3
  refine hasDerivAt_finset_sum3 (Finset.range cs.size) _ _ t (fun k _ => ?_)
  cases k with
  | zero => simpa using hasDerivAt_const t (certCoeff3D cs denom 0 * 1)
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine ((hasDerivAt_pow (m + 1) t).const_mul (certCoeff3D cs denom (m + 1))).congr_deriv ?_
    push_cast; ring

lemma hasDerivAt_poly1DD1_3 (cs : Array ℤ) (denom t : ℝ) :
    HasDerivAt (poly1DD1_3 cs denom) (poly1DD2_3 cs denom t) t := by
  unfold poly1DD1_3 poly1DD2_3
  refine hasDerivAt_finset_sum3 (Finset.range cs.size) _ _ t (fun k _ => ?_)
  cases k with
  | zero => simpa using hasDerivAt_const t (0 : ℝ)
  | succ m =>
    cases m with
    | zero => simpa using hasDerivAt_const t ((1 : ℝ) * certCoeff3D cs denom 1 * 1)
    | succ j =>
      have hne0 : j + 1 + 1 ≠ 0 := by omega
      have hnotle : ¬ (j + 1 + 1 ≤ 1) := by omega
      simp only [hne0, hnotle, ↓reduceIte, Nat.add_sub_cancel]
      refine ((hasDerivAt_pow (j + 1) t).const_mul
        (((j + 1 + 1 : ℕ) : ℝ) * certCoeff3D cs denom (j + 1 + 1))).congr_deriv ?_
      push_cast; ring

lemma contDiff_poly3DP (off : ℕ) (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly3DP off cs denom) := by
  unfold poly3DP
  refine ContDiff.sum (fun m _ => ?_)
  exact (((contDiff_const.mul (contDiff_fst.pow _)).mul
    ((contDiff_fst.comp contDiff_snd).pow _)).mul
    ((contDiff_snd.comp contDiff_snd).pow _))

lemma contDiff_poly3DD1 (off : ℕ) (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly3DD1 off cs denom) := by
  unfold poly3DD1
  refine ContDiff.sum (fun m _ => ?_)
  dsimp only
  by_cases h0 : (mons3D.getD m (0, 0, 0)).1 = 0
  · simp only [h0, ↓reduceIte]; exact contDiff_const
  · simp only [h0, ↓reduceIte]
    exact (((contDiff_const.mul (contDiff_fst.pow _)).mul
      ((contDiff_fst.comp contDiff_snd).pow _)).mul
      ((contDiff_snd.comp contDiff_snd).pow _))

lemma contDiff_poly3DD2 (off : ℕ) (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly3DD2 off cs denom) := by
  unfold poly3DD2
  refine ContDiff.sum (fun m _ => ?_)
  dsimp only
  by_cases h0 : (mons3D.getD m (0, 0, 0)).2.1 = 0
  · simp only [h0, ↓reduceIte]; exact contDiff_const
  · simp only [h0, ↓reduceIte]
    exact (((contDiff_const.mul (contDiff_fst.pow _)).mul
      ((contDiff_fst.comp contDiff_snd).pow _)).mul
      ((contDiff_snd.comp contDiff_snd).pow _))

lemma contDiff_poly3DD3 (off : ℕ) (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly3DD3 off cs denom) := by
  unfold poly3DD3
  refine ContDiff.sum (fun m _ => ?_)
  dsimp only
  by_cases h0 : (mons3D.getD m (0, 0, 0)).2.2 = 0
  · simp only [h0, ↓reduceIte]; exact contDiff_const
  · simp only [h0, ↓reduceIte]
    exact (((contDiff_const.mul (contDiff_fst.pow _)).mul
      ((contDiff_fst.comp contDiff_snd).pow _)).mul
      ((contDiff_snd.comp contDiff_snd).pow _))

lemma contDiff_poly3DD11 (off : ℕ) (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly3DD11 off cs denom) := by
  unfold poly3DD11
  refine ContDiff.sum (fun m _ => ?_)
  dsimp only
  by_cases h0 : (mons3D.getD m (0, 0, 0)).1 ≤ 1
  · simp only [h0, ↓reduceIte]; exact contDiff_const
  · simp only [h0, ↓reduceIte]
    exact (((contDiff_const.mul (contDiff_fst.pow _)).mul
      ((contDiff_fst.comp contDiff_snd).pow _)).mul
      ((contDiff_snd.comp contDiff_snd).pow _))

lemma contDiff_poly3DD22 (off : ℕ) (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly3DD22 off cs denom) := by
  unfold poly3DD22
  refine ContDiff.sum (fun m _ => ?_)
  dsimp only
  by_cases h0 : (mons3D.getD m (0, 0, 0)).2.1 ≤ 1
  · simp only [h0, ↓reduceIte]; exact contDiff_const
  · simp only [h0, ↓reduceIte]
    exact (((contDiff_const.mul (contDiff_fst.pow _)).mul
      ((contDiff_fst.comp contDiff_snd).pow _)).mul
      ((contDiff_snd.comp contDiff_snd).pow _))

lemma contDiff_poly3DD33 (off : ℕ) (cs : Array ℤ) (denom : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poly3DD33 off cs denom) := by
  unfold poly3DD33
  refine ContDiff.sum (fun m _ => ?_)
  dsimp only
  by_cases h0 : (mons3D.getD m (0, 0, 0)).2.2 ≤ 1
  · simp only [h0, ↓reduceIte]; exact contDiff_const
  · simp only [h0, ↓reduceIte]
    exact (((contDiff_const.mul (contDiff_fst.pow _)).mul
      ((contDiff_fst.comp contDiff_snd).pow _)).mul
      ((contDiff_snd.comp contDiff_snd).pow _))

lemma hasFDerivAt_poly3DP (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) :
    HasFDerivAt (poly3DP off cs denom)
      ((poly3DD1 off cs denom e) • linProj3_1 +
       (poly3DD2 off cs denom e) • linProj3_2 +
       (poly3DD3 off cs denom e) • linProj3_3) e := by
  unfold poly3DP poly3DD1 poly3DD2 poly3DD3
  have hsum := HasFDerivAt.sum (u := Finset.range 20) (x := e)
    (A := fun m => fun p : Space3 =>
      let ex := mons3D.getD m (0, 0, 0)
      certCoeff3D cs denom (off + m) * p.1 ^ ex.1 * p.2.1 ^ ex.2.1 * p.2.2 ^ ex.2.2)
    (fun m _ => by
      set ex := mons3D.getD m (0, 0, 0)
      set c := certCoeff3D cs denom (off + m)
      have h1 : HasFDerivAt (fun p : Space3 => p.1 ^ ex.1)
          ((if ex.1 = 0 then (0 : ℝ) else (ex.1 : ℝ) * e.1 ^ (ex.1 - 1)) • linProj3_1) e := by
        cases h_a : ex.1 with
        | zero =>
          simpa using (hasFDerivAt_const (1 : ℝ) e).congr_fderiv
            (ContinuousLinearMap.ext (fun v => by simp))
        | succ a =>
          refine ((linProj3_1.hasFDerivAt (x := e)).pow (a + 1)).congr_fderiv
            (ContinuousLinearMap.ext (fun v => ?_))
          simp [linProj3_1, smul_eq_mul]
      have h2 : HasFDerivAt (fun p : Space3 => p.2.1 ^ ex.2.1)
          ((if ex.2.1 = 0 then (0 : ℝ) else (ex.2.1 : ℝ) * e.2.1 ^ (ex.2.1 - 1)) • linProj3_2) e := by
        cases h_b : ex.2.1 with
        | zero =>
          simpa using (hasFDerivAt_const (1 : ℝ) e).congr_fderiv
            (ContinuousLinearMap.ext (fun v => by simp))
        | succ b =>
          refine ((linProj3_2.hasFDerivAt (x := e)).pow (b + 1)).congr_fderiv
            (ContinuousLinearMap.ext (fun v => ?_))
          simp [linProj3_2, smul_eq_mul]
      have h3 : HasFDerivAt (fun p : Space3 => p.2.2 ^ ex.2.2)
          ((if ex.2.2 = 0 then (0 : ℝ) else (ex.2.2 : ℝ) * e.2.2 ^ (ex.2.2 - 1)) • linProj3_3) e := by
        cases h_c : ex.2.2 with
        | zero =>
          simpa using (hasFDerivAt_const (1 : ℝ) e).congr_fderiv
            (ContinuousLinearMap.ext (fun v => by simp))
        | succ cc =>
          refine ((linProj3_3.hasFDerivAt (x := e)).pow (cc + 1)).congr_fderiv
            (ContinuousLinearMap.ext (fun v => ?_))
          simp [linProj3_3, smul_eq_mul]
      exact (((h1.const_mul c).mul h2).mul h3))
  refine hsum.congr_fderiv (ContinuousLinearMap.ext (fun v => ?_))
  simp only [sum_apply, add_apply, smul_apply, Pi.mul_apply, smul_eq_mul, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  set ex := mons3D.getD m (0, 0, 0)
  by_cases ha : ex.1 = 0 <;> by_cases hb : ex.2.1 = 0 <;> by_cases hc : ex.2.2 = 0 <;>
    simp [ha, hb, hc, linProj3_1, linProj3_2, linProj3_3] <;> ring

lemma hasDerivAt_poly3DP_1 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) :
    HasDerivAt (fun s => poly3DP off cs denom (s, e.2.1, e.2.2))
      (poly3DD1 off cs denom e) e.1 := by
  have h1 : HasFDerivAt (fun s : ℝ => (s, e.2.1, e.2.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)) e.1 :=
    (hasFDerivAt_id e.1).prodMk (hasFDerivAt_const (e.2.1, e.2.2) e.1)
  have hcomp := ((hasFDerivAt_poly3DP off cs denom e).comp e.1 h1).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [linProj3_1, linProj3_2, linProj3_3]

lemma hasDerivAt_poly3DP_2 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) :
    HasDerivAt (fun s => poly3DP off cs denom (e.1, s, e.2.2))
      (poly3DD2 off cs denom e) e.2.1 := by
  have h1 : HasFDerivAt (fun s : ℝ => (e.1, s, e.2.2))
      ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) e.2.1 :=
    (hasFDerivAt_const e.1 e.2.1).prodMk ((hasFDerivAt_id e.2.1).prodMk (hasFDerivAt_const e.2.2 e.2.1))
  have hcomp := ((hasFDerivAt_poly3DP off cs denom e).comp e.2.1 h1).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [linProj3_1, linProj3_2, linProj3_3]

lemma hasDerivAt_poly3DP_3 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) :
    HasDerivAt (fun s => poly3DP off cs denom (e.1, e.2.1, s))
      (poly3DD3 off cs denom e) e.2.2 := by
  have h1 : HasFDerivAt (fun s : ℝ => (e.1, e.2.1, s))
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) e.2.2 :=
    (hasFDerivAt_const e.1 e.2.2).prodMk ((hasFDerivAt_const e.2.1 e.2.2).prodMk (hasFDerivAt_id e.2.2))
  have hcomp := ((hasFDerivAt_poly3DP off cs denom e).comp e.2.2 h1).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [linProj3_1, linProj3_2, linProj3_3]

lemma hasDerivAt_poly3DD1_1 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) :
    HasDerivAt (fun s => poly3DD1 off cs denom (s, e.2.1, e.2.2))
      (poly3DD11 off cs denom e) e.1 := by
  unfold poly3DD1 poly3DD11
  refine hasDerivAt_finset_sum3 (Finset.range 20) _ _ e.1 (fun m _ => ?_)
  dsimp only
  set ex := mons3D.getD m (0, 0, 0)
  cases h_a : ex.1 with
  | zero => simpa [h_a] using hasDerivAt_const e.1 (0 : ℝ)
  | succ a =>
    cases a with
    | zero =>
      simpa [h_a] using hasDerivAt_const e.1
        ((1 : ℝ) * certCoeff3D cs denom (off + m) * 1 * e.2.1 ^ ex.2.1 * e.2.2 ^ ex.2.2)
    | succ j =>
      have hne0 : j + 1 + 1 ≠ 0 := by omega
      have hnotle : ¬ (j + 1 + 1 ≤ 1) := by omega
      simp only [hne0, hnotle, ↓reduceIte, Nat.add_sub_cancel]
      have hp := ((hasDerivAt_pow (j + 1) e.1).const_mul
        (((j + 1 + 1 : ℕ) : ℝ) * certCoeff3D cs denom (off + m))).mul_const
        (e.2.1 ^ ex.2.1 * e.2.2 ^ ex.2.2)
      refine (hp.congr_of_eventuallyEq (Eventually.of_forall (fun s => by ring))).congr_deriv ?_
      push_cast; ring

lemma hasDerivAt_poly3DD2_2 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) :
    HasDerivAt (fun s => poly3DD2 off cs denom (e.1, s, e.2.2))
      (poly3DD22 off cs denom e) e.2.1 := by
  unfold poly3DD2 poly3DD22
  refine hasDerivAt_finset_sum3 (Finset.range 20) _ _ e.2.1 (fun m _ => ?_)
  dsimp only
  set ex := mons3D.getD m (0, 0, 0)
  cases h_b : ex.2.1 with
  | zero => simpa [h_b] using hasDerivAt_const e.2.1 (0 : ℝ)
  | succ b =>
    cases b with
    | zero =>
      simpa [h_b] using hasDerivAt_const e.2.1
        ((1 : ℝ) * certCoeff3D cs denom (off + m) * e.1 ^ ex.1 * 1 * e.2.2 ^ ex.2.2)
    | succ j =>
      have hne0 : j + 1 + 1 ≠ 0 := by omega
      have hnotle : ¬ (j + 1 + 1 ≤ 1) := by omega
      simp only [hne0, hnotle, ↓reduceIte, Nat.add_sub_cancel]
      have hp := ((hasDerivAt_pow (j + 1) e.2.1).const_mul
        (((j + 1 + 1 : ℕ) : ℝ) * certCoeff3D cs denom (off + m) * e.1 ^ ex.1)).mul_const
        (e.2.2 ^ ex.2.2)
      refine (hp.congr_of_eventuallyEq (Eventually.of_forall (fun s => by ring))).congr_deriv ?_
      push_cast; ring

lemma hasDerivAt_poly3DD3_3 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) :
    HasDerivAt (fun s => poly3DD3 off cs denom (e.1, e.2.1, s))
      (poly3DD33 off cs denom e) e.2.2 := by
  unfold poly3DD3 poly3DD33
  refine hasDerivAt_finset_sum3 (Finset.range 20) _ _ e.2.2 (fun m _ => ?_)
  dsimp only
  set ex := mons3D.getD m (0, 0, 0)
  cases h_c : ex.2.2 with
  | zero => simpa [h_c] using hasDerivAt_const e.2.2 (0 : ℝ)
  | succ cc =>
    cases cc with
    | zero =>
      simpa [h_c] using hasDerivAt_const e.2.2
        ((1 : ℝ) * certCoeff3D cs denom (off + m) * e.1 ^ ex.1 * e.2.1 ^ ex.2.1 * 1)
    | succ j =>
      have hne0 : j + 1 + 1 ≠ 0 := by omega
      have hnotle : ¬ (j + 1 + 1 ≤ 1) := by omega
      simp only [hne0, hnotle, ↓reduceIte, Nat.add_sub_cancel]
      have hp := (hasDerivAt_pow (j + 1) e.2.2).const_mul
        (((j + 1 + 1 : ℕ) : ℝ) * certCoeff3D cs denom (off + m) * e.1 ^ ex.1 * e.2.1 ^ ex.2.1)
      refine (hp.congr_of_eventuallyEq (Eventually.of_forall (fun s => by ring))).congr_deriv ?_
      push_cast; ring

/-! ## 2. Global `C^∞` Hadamard Division at `t = 1` and Compact-Support Bounds on `Space3` -/

private def hadamardInt3 (ρ g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ρ s * g (1 + s * (t - 1))

private lemma continuous_hadamardInt3 {ρ g : ℝ → ℝ} (hρ : Continuous ρ) (hg : Continuous g) :
    Continuous (hadamardInt3 ρ g) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have heq : hadamardInt3 ρ g =
      fun t => ∫ s : ℝ, ρ s * g (1 + s * (t - 1)) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    ext t; unfold hadamardInt3; exact intervalIntegral.integral_of_le zero_le_one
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
      refine abs_le.mp ?_
      calc
        |1 + s * (t - 1)| ≤ |1| + |s * (t - 1)| := abs_add_le _ _
        _ = 1 + |s| * |t - 1| := by rw [abs_one, abs_mul]
        _ ≤ 1 + 1 * (|t₀| + 2) := by
              rw [abs_of_nonneg hs_cc.1]
              nlinarith [hs_cc.2, ht_bd, abs_nonneg (t - 1)]
        _ = R := by dsimp [R]; ring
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

private lemma hasDerivAt_hadamardInt3 {ρ g : ℝ → ℝ} (hρ : Continuous ρ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (t₀ : ℝ) :
    HasDerivAt (hadamardInt3 ρ g) (hadamardInt3 (fun s => s * ρ s) (deriv g) t₀) t₀ := by
  have heq : hadamardInt3 ρ g =
      fun t => ∫ s : ℝ, ρ s * g (1 + s * (t - 1)) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    ext t; unfold hadamardInt3; exact intervalIntegral.integral_of_le zero_le_one
  have heq' : hadamardInt3 (fun s => s * ρ s) (deriv g) t₀ =
      ∫ s : ℝ, (s * ρ s * deriv g (1 + s * (t₀ - 1))) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    unfold hadamardInt3; exact intervalIntegral.integral_of_le zero_le_one
  rw [heq, heq']
  have hdg_cont : Continuous (deriv g) := (contDiff_top_deriv3 hg).continuous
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

private lemma contDiff_nat_hadamardInt3 :
    ∀ (n : ℕ) {ρ g : ℝ → ℝ}, Continuous ρ → ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (n : ℕ∞) (hadamardInt3 ρ g)
  | 0, ρ, g, hρ, hg => contDiff_zero.mpr (continuous_hadamardInt3 hρ hg.continuous)
  | n + 1, ρ, g, hρ, hg => by
    change ContDiff ℝ ((n : WithTop ℕ∞) + 1) (hadamardInt3 ρ g)
    rw [contDiff_succ_iff_deriv]
    have hder : deriv (hadamardInt3 ρ g) = hadamardInt3 (fun s => s * ρ s) (deriv g) :=
      funext (fun t => (hasDerivAt_hadamardInt3 hρ hg t).deriv)
    refine ⟨fun t => (hasDerivAt_hadamardInt3 hρ hg t).differentiableAt,
      fun htop => by simp at htop, ?_⟩
    rw [hder]
    exact contDiff_nat_hadamardInt3 n (continuous_id.mul hρ) (contDiff_top_deriv3 hg)

lemma contDiff_hadamard_global3 {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg1 : g 1 = 0) :
    ∃ q : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
      q 1 = deriv g 1 ∧
      deriv q 1 = (1 / 2 : ℝ) * deriv (deriv g) 1 ∧
      ∀ t : ℝ, g t = (t - 1) * q t := by
  let q : ℝ → ℝ := hadamardInt3 (fun _ => 1) (deriv g)
  have hdg : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := contDiff_top_deriv3 hg
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_infty.mpr (fun n => contDiff_nat_hadamardInt3 n continuous_const hdg)
  have hq1 : q 1 = deriv g 1 := by
    dsimp [q, hadamardInt3]; simp
  have hdq1 : deriv q 1 = (1 / 2 : ℝ) * deriv (deriv g) 1 := by
    have hd := (hasDerivAt_hadamardInt3 (ρ := fun _ : ℝ => (1 : ℝ)) continuous_const hdg 1).deriv
    dsimp [q]; rw [hd]; dsimp [hadamardInt3]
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
  dsimp [q, hadamardInt3]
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

lemma exists_bound_of_continuous_zero_outside3 {R : ℝ} (_hR : 0 ≤ R) {f : Space3 → ℝ}
    (hf : Continuous f) (hzero : ∀ y : Space3, R < normSq3 y → f y = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Space3, |f y| ≤ B := by
  let rad : ℝ := Real.sqrt R + 1
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Space3) rad).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun y => ?_⟩
  by_cases hmem : y ∈ Metric.closedBall (0 : Space3) rad
  · exact (Real.norm_eq_abs _ ▸ hB₀ y hmem).trans (le_max_left _ _)
  · rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
      Prod.fst_zero, Prod.snd_zero, dist_zero_right, dist_zero_right, dist_zero_right,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, not_le, lt_max_iff, lt_max_iff] at hmem
    have hrad_pos : 0 < rad := by dsimp [rad]; positivity
    have hsqR : Real.sqrt R < rad := by dsimp [rad]; linarith
    have hR_lt_rad2 : R < rad ^ 2 := by
      rcases lt_or_ge R 0 with hneg | hnn
      · exact lt_trans hneg (sq_pos_of_pos hrad_pos)
      · calc R = (Real.sqrt R) ^ 2 := (Real.sq_sqrt hnn).symm
          _ < rad ^ 2 := pow_lt_pow_left₀ hsqR (Real.sqrt_nonneg R) (by decide)
    have hsq : R < normSq3 y := by
      unfold normSq3
      rcases hmem with h1 | h2 | h3
      · have : rad ^ 2 < y.1 ^ 2 := by
          have := pow_lt_pow_left₀ h1 hrad_pos.le (by decide : 2 ≠ 0)
          rwa [sq_abs] at this
        nlinarith [sq_nonneg y.2.1, sq_nonneg y.2.2]
      · have : rad ^ 2 < y.2.1 ^ 2 := by
          have := pow_lt_pow_left₀ h2 hrad_pos.le (by decide : 2 ≠ 0)
          rwa [sq_abs] at this
        nlinarith [sq_nonneg y.1, sq_nonneg y.2.2]
      · have : rad ^ 2 < y.2.2 ^ 2 := by
          have := pow_lt_pow_left₀ h3 hrad_pos.le (by decide : 2 ≠ 0)
          rwa [sq_abs] at this
        nlinarith [sq_nonneg y.1, sq_nonneg y.2.1]
    rw [hzero y hsq, abs_zero]
    exact le_max_right _ _

lemma exists_bound_of_piecewise_ball3 {R : ℝ} (_hR : 0 ≤ R) {f g : Space3 → ℝ}
    (hg : Continuous g)
    (hle : ∀ y : Space3, normSq3 y < R → |f y| ≤ |g y|)
    (hzero : ∀ y : Space3, R ≤ normSq3 y → f y = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Space3, |f y| ≤ B := by
  let rad : ℝ := Real.sqrt R + 1
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Space3) rad).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun y => ?_⟩
  rcases lt_or_ge (normSq3 y) R with hlt | hge
  · have hmem : y ∈ Metric.closedBall (0 : Space3) rad := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
        Prod.fst_zero, Prod.snd_zero, dist_zero_right, dist_zero_right, dist_zero_right,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, max_le_iff]
      have hR_nn : 0 ≤ R := (normSq3_nonneg y).trans hlt.le
      have hbound : ∀ a : ℝ, a ^ 2 ≤ R → |a| ≤ rad := by
        intro a ha
        have h1 : |a| ≤ Real.sqrt R := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ha
        dsimp [rad]; linarith
      unfold normSq3 at hlt
      exact ⟨hbound y.1 (by nlinarith [sq_nonneg y.2.1, sq_nonneg y.2.2]),
             hbound y.2.1 (by nlinarith [sq_nonneg y.1, sq_nonneg y.2.2]),
             hbound y.2.2 (by nlinarith [sq_nonneg y.1, sq_nonneg y.2.1])⟩
    exact (hle y hlt).trans ((Real.norm_eq_abs _ ▸ hB₀ y hmem).trans (le_max_left _ _))
  · rw [hzero y hge, abs_zero]
    exact le_max_right _ _

/-! ## 3. Truncated 3D Ellipsoid Weight and Drift Templates -/

def posPart3 (u : ℝ) : ℝ := max u 0

def posPartSq3 (u : ℝ) : ℝ := (max u 0) ^ 2

def posPartCube3 (u : ℝ) : ℝ := (max u 0) ^ 3

lemma continuous_posPart3 : Continuous posPart3 :=
  continuous_id.max continuous_const

lemma posPart3_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : posPart3 u = 0 :=
  max_eq_right hu

lemma posPart3_eq_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : posPart3 u = u :=
  max_eq_left hu

lemma posPartSq3_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : posPartSq3 u = 0 := by
  unfold posPartSq3; rw [max_eq_right hu]; ring

lemma posPartSq3_eq_sq_of_nonneg {u : ℝ} (hu : 0 ≤ u) : posPartSq3 u = u ^ 2 := by
  unfold posPartSq3; rw [max_eq_left hu]

lemma posPartCube3_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : posPartCube3 u = 0 := by
  unfold posPartCube3; rw [max_eq_right hu]; ring

lemma posPartCube3_eq_cube_of_nonneg {u : ℝ} (hu : 0 ≤ u) : posPartCube3 u = u ^ 3 := by
  unfold posPartCube3; rw [max_eq_left hu]

lemma hasDerivAt_posPartSq3 (u : ℝ) : HasDerivAt posPartSq3 (2 * posPart3 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : posPartSq3 =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with s hs
      exact posPartSq3_eq_zero_of_nonpos (le_of_lt hs)
    rw [posPart3_eq_zero_of_nonpos (le_of_lt hu), mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [posPart3_eq_zero_of_nonpos le_rfl, mul_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (fun _ => by positivity) (fun x => ?_)
      (continuous_abs.tendsto 0 |>.trans (by simp))
    simp only [sub_zero, posPartSq3_eq_zero_of_nonpos le_rfl, smul_zero, Real.norm_eq_abs]
    have h1 : 0 ≤ max x 0 := le_max_right x 0
    have h2 : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
    have hsq : |posPartSq3 x| ≤ |x| ^ 2 := by
      unfold posPartSq3; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    by_cases hx : x = 0
    · simp [hx]
    · have habs_pos : 0 < |x| := abs_pos.mpr hx
      calc
        |x|⁻¹ * |posPartSq3 x| ≤ |x|⁻¹ * |x| ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg x))
        _ = |x| := by field_simp [ne_of_gt habs_pos]
  · have hev : posPartSq3 =ᶠ[𝓝 u] fun s => s ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with s hs
      exact posPartSq3_eq_sq_of_nonneg (le_of_lt hs)
    rw [posPart3_eq_self_of_nonneg (le_of_lt hu)]
    exact ((hasDerivAt_pow 2 u).congr_deriv (by ring)).congr_of_eventuallyEq hev

lemma contDiff_posPartSq3 : ContDiff ℝ 1 posPartSq3 := by
  rw [contDiff_one_iff_deriv]
  have hder : deriv posPartSq3 = fun u => 2 * posPart3 u :=
    funext (fun u => (hasDerivAt_posPartSq3 u).deriv)
  exact ⟨fun u => (hasDerivAt_posPartSq3 u).differentiableAt,
    by rw [hder]; exact continuous_const.mul continuous_posPart3⟩

lemma hasDerivAt_posPartCube3 (u : ℝ) : HasDerivAt posPartCube3 (3 * posPartSq3 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : posPartCube3 =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with s hs
      exact posPartCube3_eq_zero_of_nonpos (le_of_lt hs)
    rw [posPartSq3_eq_zero_of_nonpos (le_of_lt hu), mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [posPartSq3_eq_zero_of_nonpos le_rfl, mul_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (fun _ => by positivity) (fun x => ?_)
      ((continuous_abs.pow 2).tendsto 0 |>.trans (by simp))
    simp only [sub_zero, posPartCube3_eq_zero_of_nonpos le_rfl, smul_zero, Real.norm_eq_abs]
    have h1 : 0 ≤ max x 0 := le_max_right x 0
    have h2 : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
    have hcb : |posPartCube3 x| ≤ |x| ^ 3 := by
      unfold posPartCube3
      rw [abs_of_nonneg (pow_nonneg h1 3)]
      exact pow_le_pow_left₀ h1 h2 3
    by_cases hx : x = 0
    · simp [hx]
    · have habs_pos : 0 < |x| := abs_pos.mpr hx
      calc
        |x|⁻¹ * |posPartCube3 x| ≤ |x|⁻¹ * |x| ^ 3 :=
          mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr (abs_nonneg x))
        _ = |x| ^ 2 := by field_simp [ne_of_gt habs_pos]
  · have hev : posPartCube3 =ᶠ[𝓝 u] fun s => s ^ 3 := by
      filter_upwards [Ioi_mem_nhds hu] with s hs
      exact posPartCube3_eq_cube_of_nonneg (le_of_lt hs)
    rw [posPartSq3_eq_sq_of_nonneg (le_of_lt hu)]
    exact ((hasDerivAt_pow 3 u).congr_deriv (by ring)).congr_of_eventuallyEq hev

lemma contDiff_posPartCube3 : ContDiff ℝ 1 posPartCube3 := by
  rw [contDiff_one_iff_deriv]
  have hder : deriv posPartCube3 = fun u => 3 * posPartSq3 u :=
    funext (fun u => (hasDerivAt_posPartCube3 u).deriv)
  exact ⟨fun u => (hasDerivAt_posPartCube3 u).differentiableAt,
    by rw [hder]; exact continuous_const.mul contDiff_posPartSq3.continuous⟩

def ellCoord3 (A₁ A₂ A₃ : ℝ) (y : Space3) : Space3 :=
  (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2)

def ellSlack3 (A₁ A₂ A₃ : ℝ) (y : Space3) : ℝ :=
  1 - ((ellCoord3 A₁ A₂ A₃ y).1 + (ellCoord3 A₁ A₂ A₃ y).2.1 + (ellCoord3 A₁ A₂ A₃ y).2.2)

lemma contDiff_ellCoord3 (A₁ A₂ A₃ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ellCoord3 A₁ A₂ A₃) :=
  ((contDiff_fst.pow 2).mul contDiff_const).prodMk
    ((((contDiff_fst.comp contDiff_snd).pow 2).mul contDiff_const).prodMk
      (((contDiff_snd.comp contDiff_snd).pow 2).mul contDiff_const))

lemma contDiff_ellSlack3 (A₁ A₂ A₃ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ellSlack3 A₁ A₂ A₃) :=
  contDiff_const.sub
    (((contDiff_fst.comp (contDiff_ellCoord3 A₁ A₂ A₃)).add
      ((contDiff_fst.comp contDiff_snd).comp (contDiff_ellCoord3 A₁ A₂ A₃))).add
      ((contDiff_snd.comp contDiff_snd).comp (contDiff_ellCoord3 A₁ A₂ A₃)))

lemma normSq3_le_of_ellSlack3_nonneg {A₁ A₂ A₃ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    {y : Space3} (hue : 0 ≤ ellSlack3 A₁ A₂ A₃ y) :
    normSq3 y ≤ A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 := by
  unfold ellSlack3 ellCoord3 at hue
  have h1 : y.1 ^ 2 * (1 / A₁) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (y.2.1 * (1 / A₂)), sq_nonneg (y.2.2 * (1 / A₃))]
  have h2 : y.2.1 ^ 2 * (1 / A₂) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (y.1 * (1 / A₁)), sq_nonneg (y.2.2 * (1 / A₃))]
  have h3 : y.2.2 ^ 2 * (1 / A₃) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (y.1 * (1 / A₁)), sq_nonneg (y.2.1 * (1 / A₂))]
  have hx1 : y.1 ^ 2 ≤ A₁ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg A₁)
    have hc : y.1 ^ 2 * (1 / A₁) ^ 2 * A₁ ^ 2 = y.1 ^ 2 := by field_simp [ne_of_gt hA₁]
    linarith
  have hx2 : y.2.1 ^ 2 ≤ A₂ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right h2 (sq_nonneg A₂)
    have hc : y.2.1 ^ 2 * (1 / A₂) ^ 2 * A₂ ^ 2 = y.2.1 ^ 2 := by field_simp [ne_of_gt hA₂]
    linarith
  have hx3 : y.2.2 ^ 2 ≤ A₃ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right h3 (sq_nonneg A₃)
    have hc : y.2.2 ^ 2 * (1 / A₃) ^ 2 * A₃ ^ 2 = y.2.2 ^ 2 := by field_simp [ne_of_gt hA₃]
    linarith
  unfold normSq3; linarith

lemma ellSlack3_ne_zero_of_not_surface {R₁ R₂ R₃ A₁ A₂ A₃ : ℝ}
    (hsurf : (A₁ = 1 ∧ A₂ = 1 ∧ A₃ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂ ∧ A₃ = R₃))
    {y : Space3} (hy : y ∉ bartaSurfaceSet3 R₁ R₂ R₃) :
    ellSlack3 A₁ A₂ A₃ y ≠ 0 := by
  intro h0
  rcases hsurf with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · subst h1 h2 h3
    apply hy; left
    unfold ellSlack3 ellCoord3 at h0
    unfold normSq3
    dsimp only at h0
    linarith
  · subst h1 h2 h3
    apply hy; right
    unfold ellSlack3 ellCoord3 at h0
    dsimp only at h0
    have heq : (y.1 / A₁) ^ 2 + (y.2.1 / A₂) ^ 2 + (y.2.2 / A₃) ^ 2 =
        y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 := by
      ring
    linarith

lemma continuous_if_normSq3_lt_one {G : Space3 → ℝ} (hG : Continuous G)
    (hbd : ∀ y : Space3, normSq3 y = 1 → G y = 0) :
    Continuous (fun y : Space3 => if normSq3 y < 1 then G y else 0) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hnorm_cont : Continuous normSq3 := contDiff_normSq3.continuous
  rcases lt_trichotomy (normSq3 y) 1 with hlt | heq | hgt
  · have hev : (fun z : Space3 => if normSq3 z < 1 then G z else 0) =ᶠ[𝓝 y] G := by
      filter_upwards [hnorm_cont.continuousAt.eventually (Iio_mem_nhds hlt)] with z hz
      simp only [hz, ↓reduceIte]
    exact hG.continuousAt.congr hev.symm
  · have hnot1 : ¬ (normSq3 y < 1) := not_lt.mpr (le_of_eq heq.symm)
    rw [ContinuousAt]
    simp only [hnot1, ↓reduceIte]
    have hG0 : G y = 0 := hbd y heq
    have hlim : Tendsto (fun z : Space3 => |G z|) (𝓝 y) (𝓝 0) := by
      have ht := (hG.abs.continuousAt (x := y)).tendsto
      rwa [hG0, abs_zero] at ht
    rw [Metric.tendsto_nhds] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with z hz
    rw [Real.dist_eq, sub_zero] at hz ⊢
    by_cases hlt : normSq3 z < 1
    · simp only [hlt, ↓reduceIte]; rwa [abs_abs] at hz
    · simp only [hlt, ↓reduceIte, abs_zero]; exact hε
  · have hnot1 : ¬ (normSq3 y < 1) := not_lt.mpr (le_of_lt hgt)
    have hev : (fun z : Space3 => if normSq3 z < 1 then G z else 0) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hnorm_cont.continuousAt.eventually (Ioi_mem_nhds hgt)] with z hz
      have hnz : ¬ (normSq3 z < 1) := not_lt.mpr (le_of_lt hz)
      simp only [hnz, ↓reduceIte]
    exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm

lemma aestronglyMeasurable_if_normSq3_lt {R : ℝ} {G : Space3 → ℝ} (hG : Continuous G) :
    AEStronglyMeasurable (fun y : Space3 => if normSq3 y < R then G y else 0) volume :=
  (Measurable.ite (measurableSet_lt contDiff_normSq3.continuous.measurable measurable_const)
    hG.measurable measurable_const).aestronglyMeasurable

lemma aestronglyMeasurable_if_ellSlack3_pos (A₁ A₂ A₃ : ℝ) {G : Space3 → ℝ} (hG : Continuous G) :
    AEStronglyMeasurable (fun y : Space3 => if 0 < ellSlack3 A₁ A₂ A₃ y then G y else 0) volume :=
  (Measurable.ite (measurableSet_lt measurable_const (contDiff_ellSlack3 A₁ A₂ A₃).continuous.measurable)
    hG.measurable measurable_const).aestronglyMeasurable

/-! ### Exponent-2 and Exponent-3 Truncated Ellipsoid Weight Pieces -/

def truncEllWeightSq3 (A₁ A₂ A₃ : ℝ) (Φ : Space3 → ℝ) (y : Space3) : ℝ :=
  posPartSq3 (ellSlack3 A₁ A₂ A₃ y) * Φ (ellCoord3 A₁ A₂ A₃ y)

def truncEllWeightSqDkk3 (A₁ A₂ A₃ : ℝ) (k : Fin 3) (Φ Φk Φkk : Space3 → ℝ) (y : Space3) : ℝ :=
  let e := ellCoord3 A₁ A₂ A₃ y
  let ue := ellSlack3 A₁ A₂ A₃ y
  let ek := coord3 k e
  let Ak := match k.val with | 0 => A₁ | 1 => A₂ | _ => A₃
  if 0 < ue then
    let dg := -2 * ue * Φ e + ue ^ 2 * Φk e
    let d2g := 2 * Φ e - 4 * ue * Φk e + ue ^ 2 * Φkk e
    (1 / Ak) ^ 2 * (2 * dg + 4 * ek * d2g)
  else 0

def truncEllWeightCube3 (A₁ A₂ A₃ : ℝ) (Φ : Space3 → ℝ) (y : Space3) : ℝ :=
  posPartCube3 (ellSlack3 A₁ A₂ A₃ y) * Φ (ellCoord3 A₁ A₂ A₃ y)

def truncEllWeightCubeDkk3 (A₁ A₂ A₃ : ℝ) (k : Fin 3) (Φ Φk Φkk : Space3 → ℝ) (y : Space3) : ℝ :=
  let e := ellCoord3 A₁ A₂ A₃ y
  let ue := ellSlack3 A₁ A₂ A₃ y
  let ek := coord3 k e
  let Ak := match k.val with | 0 => A₁ | 1 => A₂ | _ => A₃
  if 0 < ue then
    let dg := -3 * ue ^ 2 * Φ e + ue ^ 3 * Φk e
    let d2g := 6 * ue * Φ e - 6 * ue ^ 2 * Φk e + ue ^ 3 * Φkk e
    (1 / Ak) ^ 2 * (2 * dg + 4 * ek * d2g)
  else 0

private lemma hasFDerivAt_ellCoord_and_slack3 (A₁ A₂ A₃ : ℝ) (y : Space3) :
    let c1 := (1 / A₁) ^ 2
    let c2 := (1 / A₂) ^ 2
    let c3 := (1 / A₃) ^ 2
    HasFDerivAt (ellCoord3 A₁ A₂ A₃)
      (((2 * y.1 * c1) • linProj3_1).prod
        (((2 * y.2.1 * c2) • linProj3_2).prod ((2 * y.2.2 * c3) • linProj3_3))) y ∧
    HasFDerivAt (ellSlack3 A₁ A₂ A₃)
      (-((2 * y.1 * c1) • linProj3_1 + (2 * y.2.1 * c2) • linProj3_2 +
         (2 * y.2.2 * c3) • linProj3_3)) y := by
  dsimp only
  set c1 := (1 / A₁) ^ 2
  set c2 := (1 / A₂) ^ 2
  set c3 := (1 / A₃) ^ 2
  have h1 : HasFDerivAt (fun q : Space3 => q.1 ^ 2 * c1) ((2 * y.1 * c1) • linProj3_1) y := by
    refine (((linProj3_1.hasFDerivAt (x := y)).pow 2).mul_const c1).congr_fderiv
      (ContinuousLinearMap.ext (fun v => ?_))
    simp [linProj3_1, smul_eq_mul]; ring
  have h2 : HasFDerivAt (fun q : Space3 => q.2.1 ^ 2 * c2) ((2 * y.2.1 * c2) • linProj3_2) y := by
    refine (((linProj3_2.hasFDerivAt (x := y)).pow 2).mul_const c2).congr_fderiv
      (ContinuousLinearMap.ext (fun v => ?_))
    simp [linProj3_2, smul_eq_mul]; ring
  have h3 : HasFDerivAt (fun q : Space3 => q.2.2 ^ 2 * c3) ((2 * y.2.2 * c3) • linProj3_3) y := by
    refine (((linProj3_3.hasFDerivAt (x := y)).pow 2).mul_const c3).congr_fderiv
      (ContinuousLinearMap.ext (fun v => ?_))
    simp [linProj3_3, smul_eq_mul]; ring
  refine ⟨h1.prodMk (h2.prodMk h3), ?_⟩
  unfold ellSlack3 ellCoord3
  exact ((hasFDerivAt_const (1 : ℝ) y).sub ((h1.add h2).add h3)).congr_fderiv
    (ContinuousLinearMap.ext (fun v => by simp [add_assoc]))

lemma spaceGrad_truncEllWeightSq3 (A₁ A₂ A₃ : ℝ) {Φ Φ1 Φ2 Φ3 : Space3 → ℝ}
    (hfderiv : ∀ e : Space3,
      HasFDerivAt Φ ((Φ1 e) • linProj3_1 + (Φ2 e) • linProj3_2 + (Φ3 e) • linProj3_3) e)
    (y : Space3) :
    let e := ellCoord3 A₁ A₂ A₃ y
    let ue := ellSlack3 A₁ A₂ A₃ y
    spaceGrad (truncEllWeightSq3 A₁ A₂ A₃ Φ) y =
      (2 * (1 / A₁) ^ 2 * y.1 * posPart3 ue * (-2 * Φ e + ue * Φ1 e),
       2 * (1 / A₂) ^ 2 * y.2.1 * posPart3 ue * (-2 * Φ e + ue * Φ2 e),
       2 * (1 / A₃) ^ 2 * y.2.2 * posPart3 ue * (-2 * Φ e + ue * Φ3 e)) := by
  dsimp only
  set e := ellCoord3 A₁ A₂ A₃ y
  set ue := ellSlack3 A₁ A₂ A₃ y
  obtain ⟨hcoord, hslack⟩ := hasFDerivAt_ellCoord_and_slack3 A₁ A₂ A₃ y
  have hpos := HasDerivAt.comp_hasFDerivAt y (hasDerivAt_posPartSq3 ue) hslack
  have hΦc := HasFDerivAt.comp y (hfderiv e) hcoord
  have htot : HasFDerivAt (truncEllWeightSq3 A₁ A₂ A₃ Φ) _ y := hpos.mul hΦc
  unfold spaceGrad
  rw [htot.fderiv]
  rcases le_or_gt ue 0 with hue | hue
  · have hp0 : posPart3 ue = 0 := posPart3_eq_zero_of_nonpos hue
    have hps0 : posPartSq3 ue = 0 := posPartSq3_eq_zero_of_nonpos hue
    dsimp only [e, ue] at hp0 hps0 ⊢
    exact Prod.ext (by simp [hp0, hps0]) (Prod.ext (by simp [hp0, hps0]) (by simp [hp0, hps0]))
  · have hp1 : posPart3 ue = ue := posPart3_eq_self_of_nonneg (le_of_lt hue)
    have hps1 : posPartSq3 ue = ue ^ 2 := posPartSq3_eq_sq_of_nonneg (le_of_lt hue)
    dsimp only [e, ue] at hp1 hps1 ⊢
    exact Prod.ext
      (by simp [hp1, hps1, linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]; ring)
      (Prod.ext
        (by simp [hp1, hps1, linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]; ring)
        (by simp [hp1, hps1, linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]; ring))

lemma spaceGrad_truncEllWeightCube3 (A₁ A₂ A₃ : ℝ) {Φ Φ1 Φ2 Φ3 : Space3 → ℝ}
    (hfderiv : ∀ e : Space3,
      HasFDerivAt Φ ((Φ1 e) • linProj3_1 + (Φ2 e) • linProj3_2 + (Φ3 e) • linProj3_3) e)
    (y : Space3) :
    let e := ellCoord3 A₁ A₂ A₃ y
    let ue := ellSlack3 A₁ A₂ A₃ y
    spaceGrad (truncEllWeightCube3 A₁ A₂ A₃ Φ) y =
      (2 * (1 / A₁) ^ 2 * y.1 * posPartSq3 ue * (-3 * Φ e + ue * Φ1 e),
       2 * (1 / A₂) ^ 2 * y.2.1 * posPartSq3 ue * (-3 * Φ e + ue * Φ2 e),
       2 * (1 / A₃) ^ 2 * y.2.2 * posPartSq3 ue * (-3 * Φ e + ue * Φ3 e)) := by
  dsimp only
  set e := ellCoord3 A₁ A₂ A₃ y
  set ue := ellSlack3 A₁ A₂ A₃ y
  obtain ⟨hcoord, hslack⟩ := hasFDerivAt_ellCoord_and_slack3 A₁ A₂ A₃ y
  have hpos := HasDerivAt.comp_hasFDerivAt y (hasDerivAt_posPartCube3 ue) hslack
  have hΦc := HasFDerivAt.comp y (hfderiv e) hcoord
  have htot : HasFDerivAt (truncEllWeightCube3 A₁ A₂ A₃ Φ) _ y := hpos.mul hΦc
  unfold spaceGrad
  rw [htot.fderiv]
  rcases le_or_gt ue 0 with hue | hue
  · have hps0 : posPartSq3 ue = 0 := posPartSq3_eq_zero_of_nonpos hue
    have hpc0 : posPartCube3 ue = 0 := posPartCube3_eq_zero_of_nonpos hue
    dsimp only [e, ue] at hps0 hpc0 ⊢
    exact Prod.ext (by simp [hps0, hpc0]) (Prod.ext (by simp [hps0, hpc0]) (by simp [hps0, hpc0]))
  · have hps1 : posPartSq3 ue = ue ^ 2 := posPartSq3_eq_sq_of_nonneg (le_of_lt hue)
    have hpc1 : posPartCube3 ue = ue ^ 3 := posPartCube3_eq_cube_of_nonneg (le_of_lt hue)
    dsimp only [e, ue] at hps1 hpc1 ⊢
    exact Prod.ext
      (by simp [hps1, hpc1, linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]; ring)
      (Prod.ext
        (by simp [hps1, hpc1, linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]; ring)
        (by simp [hps1, hpc1, linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]; ring))

-- 1D chain-rule helper for second partial derivatives of truncated ellipsoid weights (Sq & Cube)
private lemma hasDerivAt_1d_truncSq {c rest x : ℝ} {f fx fxx : ℝ → ℝ}
    (hfx : ∀ e : ℝ, HasDerivAt f (fx e) e)
    (hfxx : ∀ e : ℝ, HasDerivAt fx (fxx e) e)
    (hne : 1 - (x ^ 2 * c + rest) ≠ 0) :
    HasDerivAt
      (fun s => 2 * c * s * posPart3 (1 - (s ^ 2 * c + rest)) *
        (-2 * f (s ^ 2 * c) + (1 - (s ^ 2 * c + rest)) * fx (s ^ 2 * c)))
      (let e1 := x ^ 2 * c
       let ue := 1 - (e1 + rest)
       if 0 < ue then
         let dg := -2 * ue * f e1 + ue ^ 2 * fx e1
         let d2g := 2 * f e1 - 4 * ue * fx e1 + ue ^ 2 * fxx e1
         c * (2 * dg + 4 * e1 * d2g)
       else 0) x := by
  have hcont_sl : Continuous (fun s : ℝ => 1 - (s ^ 2 * c + rest)) :=
    continuous_const.sub (((continuous_id.pow 2).mul continuous_const).add continuous_const)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ (0 < 1 - (x ^ 2 * c + rest)) := not_lt.mpr (le_of_lt hlt)
    simp only [hnot, ↓reduceIte]
    have hev : (fun s => 2 * c * s * posPart3 (1 - (s ^ 2 * c + rest)) *
        (-2 * f (s ^ 2 * c) + (1 - (s ^ 2 * c + rest)) * fx (s ^ 2 * c))) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont_sl.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      rw [posPart3_eq_zero_of_nonpos (le_of_lt hs)]; ring
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [hgt, ↓reduceIte]
    have hev : (fun s => 2 * c * s * posPart3 (1 - (s ^ 2 * c + rest)) *
        (-2 * f (s ^ 2 * c) + (1 - (s ^ 2 * c + rest)) * fx (s ^ 2 * c))) =ᶠ[𝓝 x]
        fun s => (2 * c * s) * (1 - (s ^ 2 * c + rest)) *
          (-2 * f (s ^ 2 * c) + (1 - (s ^ 2 * c + rest)) * fx (s ^ 2 * c)) := by
      filter_upwards [hcont_sl.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      rw [posPart3_eq_self_of_nonneg (le_of_lt hs)]
    have hxh : HasDerivAt (fun s : ℝ => s ^ 2 * c) (2 * x * c) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 x).mul_const c
    have hue_d : HasDerivAt (fun s : ℝ => 1 - (s ^ 2 * c + rest)) (-(2 * x * c)) x := by
      simpa using (hxh.add_const rest).const_sub (1 : ℝ)
    have hf_d : HasDerivAt (fun s : ℝ => f (s ^ 2 * c)) (fx (x ^ 2 * c) * (2 * x * c)) x := by
      simpa [Function.comp_def] using HasDerivAt.comp x (hfx (x ^ 2 * c)) hxh
    have hfx_d : HasDerivAt (fun s : ℝ => fx (s ^ 2 * c)) (fxx (x ^ 2 * c) * (2 * x * c)) x := by
      simpa [Function.comp_def] using HasDerivAt.comp x (hfxx (x ^ 2 * c)) hxh
    have hlin_d : HasDerivAt (fun s : ℝ => 2 * c * s) (2 * c) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * c)
    have hprod := (hlin_d.mul hue_d).mul ((hf_d.const_mul (-2)).add (hue_d.mul hfx_d))
    exact (hprod.congr_deriv
      (by dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]; ring)).congr_of_eventuallyEq hev

private lemma hasDerivAt_1d_truncCube {c rest x : ℝ} {f fx fxx : ℝ → ℝ}
    (hfx : ∀ e : ℝ, HasDerivAt f (fx e) e)
    (hfxx : ∀ e : ℝ, HasDerivAt fx (fxx e) e)
    (hne : 1 - (x ^ 2 * c + rest) ≠ 0) :
    HasDerivAt
      (fun s => 2 * c * s * posPartSq3 (1 - (s ^ 2 * c + rest)) *
        (-3 * f (s ^ 2 * c) + (1 - (s ^ 2 * c + rest)) * fx (s ^ 2 * c)))
      (let e1 := x ^ 2 * c
       let ue := 1 - (e1 + rest)
       if 0 < ue then
         let dg := -3 * ue ^ 2 * f e1 + ue ^ 3 * fx e1
         let d2g := 6 * ue * f e1 - 6 * ue ^ 2 * fx e1 + ue ^ 3 * fxx e1
         c * (2 * dg + 4 * e1 * d2g)
       else 0) x := by
  have hcont_sl : Continuous (fun s : ℝ => 1 - (s ^ 2 * c + rest)) :=
    continuous_const.sub (((continuous_id.pow 2).mul continuous_const).add continuous_const)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ (0 < 1 - (x ^ 2 * c + rest)) := not_lt.mpr (le_of_lt hlt)
    simp only [hnot, ↓reduceIte]
    have hev : (fun s => 2 * c * s * posPartSq3 (1 - (s ^ 2 * c + rest)) *
        (-3 * f (s ^ 2 * c) + (1 - (s ^ 2 * c + rest)) * fx (s ^ 2 * c))) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont_sl.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      rw [posPartSq3_eq_zero_of_nonpos (le_of_lt hs)]; ring
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [hgt, ↓reduceIte]
    have hev : (fun s => 2 * c * s * posPartSq3 (1 - (s ^ 2 * c + rest)) *
        (-3 * f (s ^ 2 * c) + (1 - (s ^ 2 * c + rest)) * fx (s ^ 2 * c))) =ᶠ[𝓝 x]
        fun s => (2 * c * s) * (1 - (s ^ 2 * c + rest)) ^ 2 *
          (-3 * f (s ^ 2 * c) + (1 - (s ^ 2 * c + rest)) * fx (s ^ 2 * c)) := by
      filter_upwards [hcont_sl.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      rw [posPartSq3_eq_sq_of_nonneg (le_of_lt hs)]
    have hxh : HasDerivAt (fun s : ℝ => s ^ 2 * c) (2 * x * c) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 x).mul_const c
    have hue_d : HasDerivAt (fun s : ℝ => 1 - (s ^ 2 * c + rest)) (-(2 * x * c)) x := by
      simpa using (hxh.add_const rest).const_sub (1 : ℝ)
    have hue2_d : HasDerivAt (fun s : ℝ => (1 - (s ^ 2 * c + rest)) ^ 2)
        (2 * (1 - (x ^ 2 * c + rest)) * (-(2 * x * c))) x := by
      have hp := hue_d.pow 2
      change HasDerivAt (fun s : ℝ => (1 - (s ^ 2 * c + rest)) ^ 2) _ x at hp
      exact hp.congr_deriv (by ring)
    have hf_d : HasDerivAt (fun s : ℝ => f (s ^ 2 * c)) (fx (x ^ 2 * c) * (2 * x * c)) x := by
      simpa [Function.comp_def] using HasDerivAt.comp x (hfx (x ^ 2 * c)) hxh
    have hfx_d : HasDerivAt (fun s : ℝ => fx (s ^ 2 * c)) (fxx (x ^ 2 * c) * (2 * x * c)) x := by
      simpa [Function.comp_def] using HasDerivAt.comp x (hfxx (x ^ 2 * c)) hxh
    have hlin_d : HasDerivAt (fun s : ℝ => 2 * c * s) (2 * c) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * c)
    have hprod := (hlin_d.mul hue2_d).mul ((hf_d.const_mul (-3)).add (hue_d.mul hfx_d))
    exact (hprod.congr_deriv
      (by dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]; ring)).congr_of_eventuallyEq hev

def truncEllWeightSqPiece3 (R₁ R₂ R₃ A₁ A₂ A₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hsurf : (A₁ = 1 ∧ A₂ = 1 ∧ A₃ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂ ∧ A₃ = R₃))
    (Φ Φ1 Φ2 Φ3 Φ11 Φ22 Φ33 : Space3 → ℝ)
    (hΦ : ContDiff ℝ 1 Φ)
    (hΦ1_c : Continuous Φ1) (hΦ2_c : Continuous Φ2) (hΦ3_c : Continuous Φ3)
    (hΦ11_c : Continuous Φ11) (hΦ22_c : Continuous Φ22) (hΦ33_c : Continuous Φ33)
    (hfderiv : ∀ e : Space3,
      HasFDerivAt Φ ((Φ1 e) • linProj3_1 + (Φ2 e) • linProj3_2 + (Φ3 e) • linProj3_3) e)
    (hd1 : ∀ e : Space3, HasDerivAt (fun s => Φ (s, e.2.1, e.2.2)) (Φ1 e) e.1)
    (hd11 : ∀ e : Space3, HasDerivAt (fun s => Φ1 (s, e.2.1, e.2.2)) (Φ11 e) e.1)
    (hd2 : ∀ e : Space3, HasDerivAt (fun s => Φ (e.1, s, e.2.2)) (Φ2 e) e.2.1)
    (hd22 : ∀ e : Space3, HasDerivAt (fun s => Φ2 (e.1, s, e.2.2)) (Φ22 e) e.2.1)
    (hd3 : ∀ e : Space3, HasDerivAt (fun s => Φ (e.1, e.2.1, s)) (Φ3 e) e.2.2)
    (hd33 : ∀ e : Space3, HasDerivAt (fun s => Φ3 (e.1, e.2.1, s)) (Φ33 e) e.2.2) :
    WeightPiece3 R₁ R₂ R₃ where
  w := truncEllWeightSq3 A₁ A₂ A₃ Φ
  w11 := truncEllWeightSqDkk3 A₁ A₂ A₃ ⟨0, by decide⟩ Φ Φ1 Φ11
  w22 := truncEllWeightSqDkk3 A₁ A₂ A₃ ⟨1, by decide⟩ Φ Φ2 Φ22
  w33 := truncEllWeightSqDkk3 A₁ A₂ A₃ ⟨2, by decide⟩ Φ Φ3 Φ33
  contDiff_w :=
    (contDiff_posPartSq3.comp ((contDiff_ellSlack3 A₁ A₂ A₃).of_le (by simp))).mul
      (hΦ.comp ((contDiff_ellCoord3 A₁ A₂ A₃).of_le (by simp)))
  w_bdd := by
    let R : ℝ := A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hw_cd : ContDiff ℝ 1 (truncEllWeightSq3 A₁ A₂ A₃ Φ) :=
      (contDiff_posPartSq3.comp ((contDiff_ellSlack3 A₁ A₂ A₃).of_le (by simp))).mul
        (hΦ.comp ((contDiff_ellCoord3 A₁ A₂ A₃).of_le (by simp)))
    have hsl_neg : ∀ y : Space3, R < normSq3 y → ellSlack3 A₁ A₂ A₃ y < 0 := by
      intro y hy; by_contra hnn; push Not at hnn
      linarith [normSq3_le_of_ellSlack3_nonneg hA₁ hA₂ hA₃ hnn]
    obtain ⟨B0, hB0, hb0⟩ := exists_bound_of_continuous_zero_outside3 hR hw_cd.continuous
      (fun y hy => by unfold truncEllWeightSq3; rw [posPartSq3_eq_zero_of_nonpos (hsl_neg y hy).le, zero_mul])
    obtain ⟨B1, hB1, hb1⟩ := exists_bound_of_continuous_zero_outside3 hR
      (continuous_coord3_spaceGrad hw_cd ⟨0, by decide⟩)
      (fun y hy => by
        change (spaceGrad (truncEllWeightSq3 A₁ A₂ A₃ Φ) y).1 = 0
        rw [spaceGrad_truncEllWeightSq3 A₁ A₂ A₃ hfderiv y]
        rw [posPart3_eq_zero_of_nonpos (hsl_neg y hy).le]; ring)
    obtain ⟨B2, hB2, hb2⟩ := exists_bound_of_continuous_zero_outside3 hR
      (continuous_coord3_spaceGrad hw_cd ⟨1, by decide⟩)
      (fun y hy => by
        change (spaceGrad (truncEllWeightSq3 A₁ A₂ A₃ Φ) y).2.1 = 0
        rw [spaceGrad_truncEllWeightSq3 A₁ A₂ A₃ hfderiv y]
        rw [posPart3_eq_zero_of_nonpos (hsl_neg y hy).le]; ring)
    obtain ⟨B3, hB3, hb3⟩ := exists_bound_of_continuous_zero_outside3 hR
      (continuous_coord3_spaceGrad hw_cd ⟨2, by decide⟩)
      (fun y hy => by
        change (spaceGrad (truncEllWeightSq3 A₁ A₂ A₃ Φ) y).2.2 = 0
        rw [spaceGrad_truncEllWeightSq3 A₁ A₂ A₃ hfderiv y]
        rw [posPart3_eq_zero_of_nonpos (hsl_neg y hy).le]; ring)
    exact ⟨B0 + B1 + B2 + B3, by positivity, fun y =>
      ⟨(hb0 y).trans (by linarith), (hb1 y).trans (by linarith),
       (hb2 y).trans (by linarith), (hb3 y).trans (by linarith)⟩⟩
  meas_w11 := by
    unfold truncEllWeightSqDkk3
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    refine aestronglyMeasurable_if_ellSlack3_pos A₁ A₂ A₃ ?_
    exact continuous_const.mul
      (((continuous_const.mul (((continuous_const.mul hc_sl).mul (hΦ.continuous.comp hc_ec)).add
        ((hc_sl.pow 2).mul (hΦ1_c.comp hc_ec))))).add
      (((continuous_const.mul (continuous_fst.comp hc_ec))).mul
        ((((continuous_const.mul (hΦ.continuous.comp hc_ec)).sub
          (((continuous_const.mul hc_sl).mul (hΦ1_c.comp hc_ec))))).add
          ((hc_sl.pow 2).mul (hΦ11_c.comp hc_ec)))))
  meas_w22 := by
    unfold truncEllWeightSqDkk3
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    refine aestronglyMeasurable_if_ellSlack3_pos A₁ A₂ A₃ ?_
    exact continuous_const.mul
      (((continuous_const.mul (((continuous_const.mul hc_sl).mul (hΦ.continuous.comp hc_ec)).add
        ((hc_sl.pow 2).mul (hΦ2_c.comp hc_ec))))).add
      (((continuous_const.mul ((continuous_fst.comp continuous_snd).comp hc_ec))).mul
        ((((continuous_const.mul (hΦ.continuous.comp hc_ec)).sub
          (((continuous_const.mul hc_sl).mul (hΦ2_c.comp hc_ec))))).add
          ((hc_sl.pow 2).mul (hΦ22_c.comp hc_ec)))))
  meas_w33 := by
    unfold truncEllWeightSqDkk3
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    refine aestronglyMeasurable_if_ellSlack3_pos A₁ A₂ A₃ ?_
    exact continuous_const.mul
      (((continuous_const.mul (((continuous_const.mul hc_sl).mul (hΦ.continuous.comp hc_ec)).add
        ((hc_sl.pow 2).mul (hΦ3_c.comp hc_ec))))).add
      (((continuous_const.mul ((continuous_snd.comp continuous_snd).comp hc_ec))).mul
        ((((continuous_const.mul (hΦ.continuous.comp hc_ec)).sub
          (((continuous_const.mul hc_sl).mul (hΦ3_c.comp hc_ec))))).add
          ((hc_sl.pow 2).mul (hΦ33_c.comp hc_ec)))))
  w2_bdd := by
    let R : ℝ := A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    have hsl_np : ∀ y : Space3, R ≤ normSq3 y → ¬ (0 < ellSlack3 A₁ A₂ A₃ y) := by
      intro y hy hpos
      have := normSq3_le_of_ellSlack3_nonneg hA₁ hA₂ hA₃ hpos.le
      dsimp [R] at hy; linarith
    have mk_b (k : Fin 3) (Φk Φkk : Space3 → ℝ) (hkc : Continuous Φk) (hkkc : Continuous Φkk) :
        ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |truncEllWeightSqDkk3 A₁ A₂ A₃ k Φ Φk Φkk y| ≤ B := by
      let g : Space3 → ℝ := fun y =>
        let e := ellCoord3 A₁ A₂ A₃ y
        let ue := ellSlack3 A₁ A₂ A₃ y
        let ek := coord3 k e
        let Ak := match k.val with | 0 => A₁ | 1 => A₂ | _ => A₃
        let dg := -2 * ue * Φ e + ue ^ 2 * Φk e
        let d2g := 2 * Φ e - 4 * ue * Φk e + ue ^ 2 * Φkk e
        (1 / Ak) ^ 2 * (2 * dg + 4 * ek * d2g)
      have hcoord_k : Continuous (fun y => coord3 k (ellCoord3 A₁ A₂ A₃ y)) := by
        fin_cases k
        · exact continuous_fst.comp hc_ec
        · exact (continuous_fst.comp continuous_snd).comp hc_ec
        · exact (continuous_snd.comp continuous_snd).comp hc_ec
      have hg_c : Continuous g :=
        continuous_const.mul
          (((continuous_const.mul (((continuous_const.mul hc_sl).mul (hΦ.continuous.comp hc_ec)).add
            ((hc_sl.pow 2).mul (hkc.comp hc_ec))))).add
          (((continuous_const.mul hcoord_k)).mul
            ((((continuous_const.mul (hΦ.continuous.comp hc_ec)).sub
              (((continuous_const.mul hc_sl).mul (hkc.comp hc_ec))))).add
              ((hc_sl.pow 2).mul (hkkc.comp hc_ec)))))
      exact exists_bound_of_piecewise_ball3 hR hg_c
        (fun y _ => by
          dsimp only [truncEllWeightSqDkk3, g]
          by_cases hue : 0 < ellSlack3 A₁ A₂ A₃ y
          · simp [hue]
          · simp [hue]; positivity)
        (fun y hy => by unfold truncEllWeightSqDkk3; simp [hsl_np y hy])
    obtain ⟨B1, hB1, hb1⟩ := mk_b ⟨0, by decide⟩ Φ1 Φ11 hΦ1_c hΦ11_c
    obtain ⟨B2, hB2, hb2⟩ := mk_b ⟨1, by decide⟩ Φ2 Φ22 hΦ2_c hΦ22_c
    obtain ⟨B3, hB3, hb3⟩ := mk_b ⟨2, by decide⟩ Φ3 Φ33 hΦ3_c hΦ33_c
    exact ⟨B1 + B2 + B3, by positivity, fun y =>
      ⟨(hb1 y).trans (by linarith), (hb2 y).trans (by linarith), (hb3 y).trans (by linarith)⟩⟩
  deriv_w11 y hy := by
    have hne := ellSlack3_ne_zero_of_not_surface hsurf hy
    have hfun : (fun s => (spaceGrad (truncEllWeightSq3 A₁ A₂ A₃ Φ) (s, y.2.1, y.2.2)).1) =
        fun s => 2 * (1 / A₁) ^ 2 * s *
          posPart3 (1 - (s ^ 2 * (1 / A₁) ^ 2 + (y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2))) *
          (-2 * Φ (s ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2) +
            (1 - (s ^ 2 * (1 / A₁) ^ 2 + (y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2))) *
              Φ1 (s ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2)) := by
      ext s; rw [spaceGrad_truncEllWeightSq3 A₁ A₂ A₃ hfderiv (s, y.2.1, y.2.2)]
      dsimp [ellSlack3, ellCoord3]; rw [add_assoc]
    rw [hfun]
    have h1d := hasDerivAt_1d_truncSq
      (c := (1 / A₁) ^ 2) (rest := y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) (x := y.1)
      (f := fun e1 => Φ (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fx := fun e1 => Φ1 (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fxx := fun e1 => Φ11 (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fun e1 => hd1 (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fun e1 => hd11 (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (by
        unfold ellSlack3 ellCoord3 at hne; dsimp only at hne
        rwa [← add_assoc])
    refine h1d.congr_deriv ?_
    unfold truncEllWeightSqDkk3 ellSlack3 ellCoord3 coord3
    dsimp only; rw [add_assoc]; rfl
  deriv_w22 y hy := by
    have hne := ellSlack3_ne_zero_of_not_surface hsurf hy
    have hfun : (fun s => (spaceGrad (truncEllWeightSq3 A₁ A₂ A₃ Φ) (y.1, s, y.2.2)).2.1) =
        fun s => 2 * (1 / A₂) ^ 2 * s *
          posPart3 (1 - (s ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2))) *
          (-2 * Φ (y.1 ^ 2 * (1 / A₁) ^ 2, s ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2) +
            (1 - (s ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2))) *
              Φ2 (y.1 ^ 2 * (1 / A₁) ^ 2, s ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2)) := by
      ext s; rw [spaceGrad_truncEllWeightSq3 A₁ A₂ A₃ hfderiv (y.1, s, y.2.2)]
      dsimp [ellSlack3, ellCoord3]
      have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + s ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
          s ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) := by ring
      rw [hr]
    rw [hfun]
    have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
        y.2.1 ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) := by ring
    have h1d := hasDerivAt_1d_truncSq
      (c := (1 / A₂) ^ 2) (rest := y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) (x := y.2.1)
      (f := fun e2 => Φ (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fx := fun e2 => Φ2 (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fxx := fun e2 => Φ22 (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fun e2 => hd2 (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fun e2 => hd22 (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← hr])
    refine h1d.congr_deriv ?_
    unfold truncEllWeightSqDkk3 ellSlack3 ellCoord3 coord3
    dsimp only; rw [hr]; rfl
  deriv_w33 y hy := by
    have hne := ellSlack3_ne_zero_of_not_surface hsurf hy
    have hfun : (fun s => (spaceGrad (truncEllWeightSq3 A₁ A₂ A₃ Φ) (y.1, y.2.1, s)).2.2) =
        fun s => 2 * (1 / A₃) ^ 2 * s *
          posPart3 (1 - (s ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2))) *
          (-2 * Φ (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, s ^ 2 * (1 / A₃) ^ 2) +
            (1 - (s ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2))) *
              Φ3 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, s ^ 2 * (1 / A₃) ^ 2)) := by
      ext s; rw [spaceGrad_truncEllWeightSq3 A₁ A₂ A₃ hfderiv (y.1, y.2.1, s)]
      dsimp [ellSlack3, ellCoord3]
      have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + s ^ 2 * (1 / A₃) ^ 2 =
          s ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) := by ring
      rw [hr]
    rw [hfun]
    have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
        y.2.2 ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) := by ring
    have h1d := hasDerivAt_1d_truncSq
      (c := (1 / A₃) ^ 2) (rest := y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) (x := y.2.2)
      (f := fun e3 => Φ (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (fx := fun e3 => Φ3 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (fxx := fun e3 => Φ33 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (fun e3 => hd3 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (fun e3 => hd33 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← hr])
    refine h1d.congr_deriv ?_
    unfold truncEllWeightSqDkk3 ellSlack3 ellCoord3 coord3
    dsimp only; rw [hr]; rfl

def truncEllWeightCubePiece3 (R₁ R₂ R₃ A₁ A₂ A₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hsurf : (A₁ = 1 ∧ A₂ = 1 ∧ A₃ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂ ∧ A₃ = R₃))
    (Φ Φ1 Φ2 Φ3 Φ11 Φ22 Φ33 : Space3 → ℝ)
    (hΦ : ContDiff ℝ 1 Φ)
    (hΦ1_c : Continuous Φ1) (hΦ2_c : Continuous Φ2) (hΦ3_c : Continuous Φ3)
    (hΦ11_c : Continuous Φ11) (hΦ22_c : Continuous Φ22) (hΦ33_c : Continuous Φ33)
    (hfderiv : ∀ e : Space3,
      HasFDerivAt Φ ((Φ1 e) • linProj3_1 + (Φ2 e) • linProj3_2 + (Φ3 e) • linProj3_3) e)
    (hd1 : ∀ e : Space3, HasDerivAt (fun s => Φ (s, e.2.1, e.2.2)) (Φ1 e) e.1)
    (hd11 : ∀ e : Space3, HasDerivAt (fun s => Φ1 (s, e.2.1, e.2.2)) (Φ11 e) e.1)
    (hd2 : ∀ e : Space3, HasDerivAt (fun s => Φ (e.1, s, e.2.2)) (Φ2 e) e.2.1)
    (hd22 : ∀ e : Space3, HasDerivAt (fun s => Φ2 (e.1, s, e.2.2)) (Φ22 e) e.2.1)
    (hd3 : ∀ e : Space3, HasDerivAt (fun s => Φ (e.1, e.2.1, s)) (Φ3 e) e.2.2)
    (hd33 : ∀ e : Space3, HasDerivAt (fun s => Φ3 (e.1, e.2.1, s)) (Φ33 e) e.2.2) :
    WeightPiece3 R₁ R₂ R₃ where
  w := truncEllWeightCube3 A₁ A₂ A₃ Φ
  w11 := truncEllWeightCubeDkk3 A₁ A₂ A₃ ⟨0, by decide⟩ Φ Φ1 Φ11
  w22 := truncEllWeightCubeDkk3 A₁ A₂ A₃ ⟨1, by decide⟩ Φ Φ2 Φ22
  w33 := truncEllWeightCubeDkk3 A₁ A₂ A₃ ⟨2, by decide⟩ Φ Φ3 Φ33
  contDiff_w :=
    (contDiff_posPartCube3.comp ((contDiff_ellSlack3 A₁ A₂ A₃).of_le (by simp))).mul
      (hΦ.comp ((contDiff_ellCoord3 A₁ A₂ A₃).of_le (by simp)))
  w_bdd := by
    let R : ℝ := A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hw_cd : ContDiff ℝ 1 (truncEllWeightCube3 A₁ A₂ A₃ Φ) :=
      (contDiff_posPartCube3.comp ((contDiff_ellSlack3 A₁ A₂ A₃).of_le (by simp))).mul
        (hΦ.comp ((contDiff_ellCoord3 A₁ A₂ A₃).of_le (by simp)))
    have hsl_neg : ∀ y : Space3, R < normSq3 y → ellSlack3 A₁ A₂ A₃ y < 0 := by
      intro y hy; by_contra hnn; push Not at hnn
      linarith [normSq3_le_of_ellSlack3_nonneg hA₁ hA₂ hA₃ hnn]
    obtain ⟨B0, hB0, hb0⟩ := exists_bound_of_continuous_zero_outside3 hR hw_cd.continuous
      (fun y hy => by unfold truncEllWeightCube3; rw [posPartCube3_eq_zero_of_nonpos (hsl_neg y hy).le, zero_mul])
    obtain ⟨B1, hB1, hb1⟩ := exists_bound_of_continuous_zero_outside3 hR
      (continuous_coord3_spaceGrad hw_cd ⟨0, by decide⟩)
      (fun y hy => by
        change (spaceGrad (truncEllWeightCube3 A₁ A₂ A₃ Φ) y).1 = 0
        rw [spaceGrad_truncEllWeightCube3 A₁ A₂ A₃ hfderiv y]
        rw [posPartSq3_eq_zero_of_nonpos (hsl_neg y hy).le]; ring)
    obtain ⟨B2, hB2, hb2⟩ := exists_bound_of_continuous_zero_outside3 hR
      (continuous_coord3_spaceGrad hw_cd ⟨1, by decide⟩)
      (fun y hy => by
        change (spaceGrad (truncEllWeightCube3 A₁ A₂ A₃ Φ) y).2.1 = 0
        rw [spaceGrad_truncEllWeightCube3 A₁ A₂ A₃ hfderiv y]
        rw [posPartSq3_eq_zero_of_nonpos (hsl_neg y hy).le]; ring)
    obtain ⟨B3, hB3, hb3⟩ := exists_bound_of_continuous_zero_outside3 hR
      (continuous_coord3_spaceGrad hw_cd ⟨2, by decide⟩)
      (fun y hy => by
        change (spaceGrad (truncEllWeightCube3 A₁ A₂ A₃ Φ) y).2.2 = 0
        rw [spaceGrad_truncEllWeightCube3 A₁ A₂ A₃ hfderiv y]
        rw [posPartSq3_eq_zero_of_nonpos (hsl_neg y hy).le]; ring)
    exact ⟨B0 + B1 + B2 + B3, by positivity, fun y =>
      ⟨(hb0 y).trans (by linarith), (hb1 y).trans (by linarith),
       (hb2 y).trans (by linarith), (hb3 y).trans (by linarith)⟩⟩
  meas_w11 := by
    unfold truncEllWeightCubeDkk3
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    refine aestronglyMeasurable_if_ellSlack3_pos A₁ A₂ A₃ ?_
    exact continuous_const.mul
      (((continuous_const.mul (((continuous_const.mul (hc_sl.pow 2)).mul (hΦ.continuous.comp hc_ec)).add
        ((hc_sl.pow 3).mul (hΦ1_c.comp hc_ec))))).add
      (((continuous_const.mul (continuous_fst.comp hc_ec))).mul
        ((((continuous_const.mul hc_sl).mul (hΦ.continuous.comp hc_ec)).sub
          (((continuous_const.mul (hc_sl.pow 2)).mul (hΦ1_c.comp hc_ec)))).add
          ((hc_sl.pow 3).mul (hΦ11_c.comp hc_ec)))))
  meas_w22 := by
    unfold truncEllWeightCubeDkk3
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    refine aestronglyMeasurable_if_ellSlack3_pos A₁ A₂ A₃ ?_
    exact continuous_const.mul
      (((continuous_const.mul (((continuous_const.mul (hc_sl.pow 2)).mul (hΦ.continuous.comp hc_ec)).add
        ((hc_sl.pow 3).mul (hΦ2_c.comp hc_ec))))).add
      (((continuous_const.mul ((continuous_fst.comp continuous_snd).comp hc_ec))).mul
        ((((continuous_const.mul hc_sl).mul (hΦ.continuous.comp hc_ec)).sub
          (((continuous_const.mul (hc_sl.pow 2)).mul (hΦ2_c.comp hc_ec)))).add
          ((hc_sl.pow 3).mul (hΦ22_c.comp hc_ec)))))
  meas_w33 := by
    unfold truncEllWeightCubeDkk3
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    refine aestronglyMeasurable_if_ellSlack3_pos A₁ A₂ A₃ ?_
    exact continuous_const.mul
      (((continuous_const.mul (((continuous_const.mul (hc_sl.pow 2)).mul (hΦ.continuous.comp hc_ec)).add
        ((hc_sl.pow 3).mul (hΦ3_c.comp hc_ec))))).add
      (((continuous_const.mul ((continuous_snd.comp continuous_snd).comp hc_ec))).mul
        ((((continuous_const.mul hc_sl).mul (hΦ.continuous.comp hc_ec)).sub
          (((continuous_const.mul (hc_sl.pow 2)).mul (hΦ3_c.comp hc_ec)))).add
          ((hc_sl.pow 3).mul (hΦ33_c.comp hc_ec)))))
  w2_bdd := by
    let R : ℝ := A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    have hsl_np : ∀ y : Space3, R ≤ normSq3 y → ¬ (0 < ellSlack3 A₁ A₂ A₃ y) := by
      intro y hy hpos
      have := normSq3_le_of_ellSlack3_nonneg hA₁ hA₂ hA₃ hpos.le
      dsimp [R] at hy; linarith
    have mk_b (k : Fin 3) (Φk Φkk : Space3 → ℝ) (hkc : Continuous Φk) (hkkc : Continuous Φkk) :
        ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |truncEllWeightCubeDkk3 A₁ A₂ A₃ k Φ Φk Φkk y| ≤ B := by
      let g : Space3 → ℝ := fun y =>
        let e := ellCoord3 A₁ A₂ A₃ y
        let ue := ellSlack3 A₁ A₂ A₃ y
        let ek := coord3 k e
        let Ak := match k.val with | 0 => A₁ | 1 => A₂ | _ => A₃
        let dg := -3 * ue ^ 2 * Φ e + ue ^ 3 * Φk e
        let d2g := 6 * ue * Φ e - 6 * ue ^ 2 * Φk e + ue ^ 3 * Φkk e
        (1 / Ak) ^ 2 * (2 * dg + 4 * ek * d2g)
      have hcoord_k : Continuous (fun y => coord3 k (ellCoord3 A₁ A₂ A₃ y)) := by
        fin_cases k
        · exact continuous_fst.comp hc_ec
        · exact (continuous_fst.comp continuous_snd).comp hc_ec
        · exact (continuous_snd.comp continuous_snd).comp hc_ec
      have hg_c : Continuous g :=
        continuous_const.mul
          (((continuous_const.mul (((continuous_const.mul (hc_sl.pow 2)).mul (hΦ.continuous.comp hc_ec)).add
            ((hc_sl.pow 3).mul (hkc.comp hc_ec))))).add
          (((continuous_const.mul hcoord_k)).mul
            ((((continuous_const.mul hc_sl).mul (hΦ.continuous.comp hc_ec)).sub
              (((continuous_const.mul (hc_sl.pow 2)).mul (hkc.comp hc_ec)))).add
              ((hc_sl.pow 3).mul (hkkc.comp hc_ec)))))
      exact exists_bound_of_piecewise_ball3 hR hg_c
        (fun y _ => by
          dsimp only [truncEllWeightCubeDkk3, g]
          by_cases hue : 0 < ellSlack3 A₁ A₂ A₃ y
          · simp [hue]
          · simp [hue]; positivity)
        (fun y hy => by unfold truncEllWeightCubeDkk3; simp [hsl_np y hy])
    obtain ⟨B1, hB1, hb1⟩ := mk_b ⟨0, by decide⟩ Φ1 Φ11 hΦ1_c hΦ11_c
    obtain ⟨B2, hB2, hb2⟩ := mk_b ⟨1, by decide⟩ Φ2 Φ22 hΦ2_c hΦ22_c
    obtain ⟨B3, hB3, hb3⟩ := mk_b ⟨2, by decide⟩ Φ3 Φ33 hΦ3_c hΦ33_c
    exact ⟨B1 + B2 + B3, by positivity, fun y =>
      ⟨(hb1 y).trans (by linarith), (hb2 y).trans (by linarith), (hb3 y).trans (by linarith)⟩⟩
  deriv_w11 y hy := by
    have hne := ellSlack3_ne_zero_of_not_surface hsurf hy
    have hfun : (fun s => (spaceGrad (truncEllWeightCube3 A₁ A₂ A₃ Φ) (s, y.2.1, y.2.2)).1) =
        fun s => 2 * (1 / A₁) ^ 2 * s *
          posPartSq3 (1 - (s ^ 2 * (1 / A₁) ^ 2 + (y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2))) *
          (-3 * Φ (s ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2) +
            (1 - (s ^ 2 * (1 / A₁) ^ 2 + (y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2))) *
              Φ1 (s ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2)) := by
      ext s; rw [spaceGrad_truncEllWeightCube3 A₁ A₂ A₃ hfderiv (s, y.2.1, y.2.2)]
      dsimp [ellSlack3, ellCoord3]; rw [add_assoc]
    rw [hfun]
    have h1d := hasDerivAt_1d_truncCube
      (c := (1 / A₁) ^ 2) (rest := y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) (x := y.1)
      (f := fun e1 => Φ (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fx := fun e1 => Φ1 (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fxx := fun e1 => Φ11 (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fun e1 => hd1 (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fun e1 => hd11 (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← add_assoc])
    refine h1d.congr_deriv ?_
    unfold truncEllWeightCubeDkk3 ellSlack3 ellCoord3 coord3
    dsimp only; rw [add_assoc]; rfl
  deriv_w22 y hy := by
    have hne := ellSlack3_ne_zero_of_not_surface hsurf hy
    have hfun : (fun s => (spaceGrad (truncEllWeightCube3 A₁ A₂ A₃ Φ) (y.1, s, y.2.2)).2.1) =
        fun s => 2 * (1 / A₂) ^ 2 * s *
          posPartSq3 (1 - (s ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2))) *
          (-3 * Φ (y.1 ^ 2 * (1 / A₁) ^ 2, s ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2) +
            (1 - (s ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2))) *
              Φ2 (y.1 ^ 2 * (1 / A₁) ^ 2, s ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2)) := by
      ext s; rw [spaceGrad_truncEllWeightCube3 A₁ A₂ A₃ hfderiv (y.1, s, y.2.2)]
      dsimp [ellSlack3, ellCoord3]
      have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + s ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
          s ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) := by ring
      rw [hr]
    rw [hfun]
    have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
        y.2.1 ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) := by ring
    have h1d := hasDerivAt_1d_truncCube
      (c := (1 / A₂) ^ 2) (rest := y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) (x := y.2.1)
      (f := fun e2 => Φ (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fx := fun e2 => Φ2 (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fxx := fun e2 => Φ22 (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fun e2 => hd2 (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (fun e2 => hd22 (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
      (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← hr])
    refine h1d.congr_deriv ?_
    unfold truncEllWeightCubeDkk3 ellSlack3 ellCoord3 coord3
    dsimp only; rw [hr]; rfl
  deriv_w33 y hy := by
    have hne := ellSlack3_ne_zero_of_not_surface hsurf hy
    have hfun : (fun s => (spaceGrad (truncEllWeightCube3 A₁ A₂ A₃ Φ) (y.1, y.2.1, s)).2.2) =
        fun s => 2 * (1 / A₃) ^ 2 * s *
          posPartSq3 (1 - (s ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2))) *
          (-3 * Φ (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, s ^ 2 * (1 / A₃) ^ 2) +
            (1 - (s ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2))) *
              Φ3 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, s ^ 2 * (1 / A₃) ^ 2)) := by
      ext s; rw [spaceGrad_truncEllWeightCube3 A₁ A₂ A₃ hfderiv (y.1, y.2.1, s)]
      dsimp [ellSlack3, ellCoord3]
      have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + s ^ 2 * (1 / A₃) ^ 2 =
          s ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) := by ring
      rw [hr]
    rw [hfun]
    have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
        y.2.2 ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) := by ring
    have h1d := hasDerivAt_1d_truncCube
      (c := (1 / A₃) ^ 2) (rest := y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) (x := y.2.2)
      (f := fun e3 => Φ (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (fx := fun e3 => Φ3 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (fxx := fun e3 => Φ33 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (fun e3 => hd3 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (fun e3 => hd33 (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
      (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← hr])
    refine h1d.congr_deriv ?_
    unfold truncEllWeightCubeDkk3 ellSlack3 ellCoord3 coord3
    dsimp only; rw [hr]; rfl

def truncPoly3WeightSqPiece3 (R₁ R₂ R₃ A₁ A₂ A₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hsurf : (A₁ = 1 ∧ A₂ = 1 ∧ A₃ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂ ∧ A₃ = R₃))
    (off : ℕ) (cs : Array ℤ) (denom : ℝ) : WeightPiece3 R₁ R₂ R₃ :=
  truncEllWeightSqPiece3 R₁ R₂ R₃ A₁ A₂ A₃ hA₁ hA₂ hA₃ hsurf
    (poly3DP off cs denom)
    (poly3DD1 off cs denom) (poly3DD2 off cs denom) (poly3DD3 off cs denom)
    (poly3DD11 off cs denom) (poly3DD22 off cs denom) (poly3DD33 off cs denom)
    ((contDiff_poly3DP off cs denom).of_le (by simp))
    (contDiff_poly3DD1 off cs denom).continuous
    (contDiff_poly3DD2 off cs denom).continuous
    (contDiff_poly3DD3 off cs denom).continuous
    (contDiff_poly3DD11 off cs denom).continuous
    (contDiff_poly3DD22 off cs denom).continuous
    (contDiff_poly3DD33 off cs denom).continuous
    (hasFDerivAt_poly3DP off cs denom)
    (hasDerivAt_poly3DP_1 off cs denom) (hasDerivAt_poly3DD1_1 off cs denom)
    (hasDerivAt_poly3DP_2 off cs denom) (hasDerivAt_poly3DD2_2 off cs denom)
    (hasDerivAt_poly3DP_3 off cs denom) (hasDerivAt_poly3DD3_3 off cs denom)

def truncPoly3WeightCubePiece3 (R₁ R₂ R₃ A₁ A₂ A₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hsurf : (A₁ = 1 ∧ A₂ = 1 ∧ A₃ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂ ∧ A₃ = R₃))
    (off : ℕ) (cs : Array ℤ) (denom : ℝ) : WeightPiece3 R₁ R₂ R₃ :=
  truncEllWeightCubePiece3 R₁ R₂ R₃ A₁ A₂ A₃ hA₁ hA₂ hA₃ hsurf
    (poly3DP off cs denom)
    (poly3DD1 off cs denom) (poly3DD2 off cs denom) (poly3DD3 off cs denom)
    (poly3DD11 off cs denom) (poly3DD22 off cs denom) (poly3DD33 off cs denom)
    ((contDiff_poly3DP off cs denom).of_le (by simp))
    (contDiff_poly3DD1 off cs denom).continuous
    (contDiff_poly3DD2 off cs denom).continuous
    (contDiff_poly3DD3 off cs denom).continuous
    (contDiff_poly3DD11 off cs denom).continuous
    (contDiff_poly3DD22 off cs denom).continuous
    (contDiff_poly3DD33 off cs denom).continuous
    (hasFDerivAt_poly3DP off cs denom)
    (hasDerivAt_poly3DP_1 off cs denom) (hasDerivAt_poly3DD1_1 off cs denom)
    (hasDerivAt_poly3DP_2 off cs denom) (hasDerivAt_poly3DD2_2 off cs denom)
    (hasDerivAt_poly3DP_3 off cs denom) (hasDerivAt_poly3DD3_3 off cs denom)

/-! ### Exponent-1 and Exponent-2 Truncated Ellipsoid Drift Pieces -/

def truncEllDrift1_3 (k : Fin 3) (A₁ A₂ A₃ : ℝ) (Ψ : Space3 → ℝ) (y : Space3) : ℝ :=
  coord3 k y * posPart3 (ellSlack3 A₁ A₂ A₃ y) * Ψ (ellCoord3 A₁ A₂ A₃ y)

def truncEllDrift1D_3 (k : Fin 3) (A₁ A₂ A₃ : ℝ) (Ψ Ψk : Space3 → ℝ) (y : Space3) : ℝ :=
  let e := ellCoord3 A₁ A₂ A₃ y
  let ue := ellSlack3 A₁ A₂ A₃ y
  let ek := coord3 k e
  if 0 < ue then ue * Ψ e + 2 * ek * (-Ψ e + ue * Ψk e) else 0

def truncEllDrift2_3 (k : Fin 3) (A₁ A₂ A₃ : ℝ) (Ψ : Space3 → ℝ) (y : Space3) : ℝ :=
  coord3 k y * posPartSq3 (ellSlack3 A₁ A₂ A₃ y) * Ψ (ellCoord3 A₁ A₂ A₃ y)

def truncEllDrift2D_3 (k : Fin 3) (A₁ A₂ A₃ : ℝ) (Ψ Ψk : Space3 → ℝ) (y : Space3) : ℝ :=
  let e := ellCoord3 A₁ A₂ A₃ y
  let ue := ellSlack3 A₁ A₂ A₃ y
  let ek := coord3 k e
  if 0 < ue then ue ^ 2 * Ψ e + 2 * ek * (-2 * ue * Ψ e + ue ^ 2 * Ψk e) else 0

lemma continuous_coord3_k (k : Fin 3) : Continuous (coord3 k) := by
  fin_cases k
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma hasDerivAt_1d_drift1 {c rest x : ℝ} {g gx : ℝ → ℝ}
    (hgx : ∀ e : ℝ, HasDerivAt g (gx e) e)
    (hne : 1 - (x ^ 2 * c + rest) ≠ 0) :
    HasDerivAt
      (fun s => s * posPart3 (1 - (s ^ 2 * c + rest)) * g (s ^ 2 * c))
      (let e1 := x ^ 2 * c
       let ue := 1 - (e1 + rest)
       if 0 < ue then ue * g e1 + 2 * e1 * (-g e1 + ue * gx e1) else 0) x := by
  have hcont_sl : Continuous (fun s : ℝ => 1 - (s ^ 2 * c + rest)) :=
    continuous_const.sub (((continuous_id.pow 2).mul continuous_const).add continuous_const)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ (0 < 1 - (x ^ 2 * c + rest)) := not_lt.mpr (le_of_lt hlt)
    simp only [hnot, ↓reduceIte]
    have hev : (fun s => s * posPart3 (1 - (s ^ 2 * c + rest)) * g (s ^ 2 * c)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont_sl.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      rw [posPart3_eq_zero_of_nonpos (le_of_lt hs)]; ring
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [hgt, ↓reduceIte]
    have hev : (fun s => s * posPart3 (1 - (s ^ 2 * c + rest)) * g (s ^ 2 * c)) =ᶠ[𝓝 x]
        fun s => s * (1 - (s ^ 2 * c + rest)) * g (s ^ 2 * c) := by
      filter_upwards [hcont_sl.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      rw [posPart3_eq_self_of_nonneg (le_of_lt hs)]
    have hxh : HasDerivAt (fun s : ℝ => s ^ 2 * c) (2 * x * c) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 x).mul_const c
    have hue_d : HasDerivAt (fun s : ℝ => 1 - (s ^ 2 * c + rest)) (-(2 * x * c)) x := by
      simpa using (hxh.add_const rest).const_sub (1 : ℝ)
    have hg_d : HasDerivAt (fun s : ℝ => g (s ^ 2 * c)) (gx (x ^ 2 * c) * (2 * x * c)) x := by
      simpa [Function.comp_def] using HasDerivAt.comp x (hgx (x ^ 2 * c)) hxh
    exact ((((hasDerivAt_id' x).mul hue_d).mul hg_d).congr_deriv
      (by dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]; ring)).congr_of_eventuallyEq hev

private lemma hasDerivAt_1d_drift2 {c rest x : ℝ} {g gx : ℝ → ℝ}
    (hgx : ∀ e : ℝ, HasDerivAt g (gx e) e)
    (hne : 1 - (x ^ 2 * c + rest) ≠ 0) :
    HasDerivAt
      (fun s => s * posPartSq3 (1 - (s ^ 2 * c + rest)) * g (s ^ 2 * c))
      (let e1 := x ^ 2 * c
       let ue := 1 - (e1 + rest)
       if 0 < ue then ue ^ 2 * g e1 + 2 * e1 * (-2 * ue * g e1 + ue ^ 2 * gx e1) else 0) x := by
  have hcont_sl : Continuous (fun s : ℝ => 1 - (s ^ 2 * c + rest)) :=
    continuous_const.sub (((continuous_id.pow 2).mul continuous_const).add continuous_const)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ (0 < 1 - (x ^ 2 * c + rest)) := not_lt.mpr (le_of_lt hlt)
    simp only [hnot, ↓reduceIte]
    have hev : (fun s => s * posPartSq3 (1 - (s ^ 2 * c + rest)) * g (s ^ 2 * c)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont_sl.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
      rw [posPartSq3_eq_zero_of_nonpos (le_of_lt hs)]; ring
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [hgt, ↓reduceIte]
    have hev : (fun s => s * posPartSq3 (1 - (s ^ 2 * c + rest)) * g (s ^ 2 * c)) =ᶠ[𝓝 x]
        fun s => s * (1 - (s ^ 2 * c + rest)) ^ 2 * g (s ^ 2 * c) := by
      filter_upwards [hcont_sl.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      rw [posPartSq3_eq_sq_of_nonneg (le_of_lt hs)]
    have hxh : HasDerivAt (fun s : ℝ => s ^ 2 * c) (2 * x * c) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 x).mul_const c
    have hue_d : HasDerivAt (fun s : ℝ => 1 - (s ^ 2 * c + rest)) (-(2 * x * c)) x := by
      simpa using (hxh.add_const rest).const_sub (1 : ℝ)
    have hue2_d : HasDerivAt (fun s : ℝ => (1 - (s ^ 2 * c + rest)) ^ 2)
        (2 * (1 - (x ^ 2 * c + rest)) * (-(2 * x * c))) x := by
      have hp := hue_d.pow 2
      change HasDerivAt (fun s : ℝ => (1 - (s ^ 2 * c + rest)) ^ 2) _ x at hp
      exact hp.congr_deriv (by ring)
    have hg_d : HasDerivAt (fun s : ℝ => g (s ^ 2 * c)) (gx (x ^ 2 * c) * (2 * x * c)) x := by
      simpa [Function.comp_def] using HasDerivAt.comp x (hgx (x ^ 2 * c)) hxh
    exact ((((hasDerivAt_id' x).mul hue2_d).mul hg_d).congr_deriv
      (by dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]; ring)).congr_of_eventuallyEq hev

def truncEllDrift1Piece3 (k : Fin 3) (R₁ R₂ R₃ A₁ A₂ A₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hsurf : (A₁ = 1 ∧ A₂ = 1 ∧ A₃ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂ ∧ A₃ = R₃))
    (Ψ Ψk : Space3 → ℝ) (hΨ : Continuous Ψ) (hΨk : Continuous Ψk)
    (hdk : ∀ e : Space3,
      match k.val with
      | 0 => HasDerivAt (fun s => Ψ (s, e.2.1, e.2.2)) (Ψk e) e.1
      | 1 => HasDerivAt (fun s => Ψ (e.1, s, e.2.2)) (Ψk e) e.2.1
      | _ => HasDerivAt (fun s => Ψ (e.1, e.2.1, s)) (Ψk e) e.2.2) :
    DriftPiece3 k R₁ R₂ R₃ where
  U := truncEllDrift1_3 k A₁ A₂ A₃ Ψ
  dU := truncEllDrift1D_3 k A₁ A₂ A₃ Ψ Ψk
  cont_U :=
    ((continuous_coord3_k k).mul (continuous_posPart3.comp (contDiff_ellSlack3 A₁ A₂ A₃).continuous)).mul
      (hΨ.comp (contDiff_ellCoord3 A₁ A₂ A₃).continuous)
  U_bdd := by
    let R : ℝ := A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2
    have hR : 0 ≤ R := by dsimp [R]; positivity
    exact exists_bound_of_continuous_zero_outside3 hR
      (((continuous_coord3_k k).mul (continuous_posPart3.comp (contDiff_ellSlack3 A₁ A₂ A₃).continuous)).mul
        (hΨ.comp (contDiff_ellCoord3 A₁ A₂ A₃).continuous))
      (fun y hy => by
        have hsl : ellSlack3 A₁ A₂ A₃ y < 0 := by
          by_contra hnn; push Not at hnn; linarith [normSq3_le_of_ellSlack3_nonneg hA₁ hA₂ hA₃ hnn]
        unfold truncEllDrift1_3; rw [posPart3_eq_zero_of_nonpos hsl.le]; ring)
  meas_dU := by
    unfold truncEllDrift1D_3
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    exact aestronglyMeasurable_if_ellSlack3_pos A₁ A₂ A₃
      ((hc_sl.mul (hΨ.comp hc_ec)).add
        (((continuous_const.mul ((continuous_coord3_k k).comp hc_ec))).mul
          (((hΨ.comp hc_ec).neg).add (hc_sl.mul (hΨk.comp hc_ec)))))
  dU_bdd := by
    let R : ℝ := A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    let g : Space3 → ℝ := fun y =>
      let e := ellCoord3 A₁ A₂ A₃ y
      let ue := ellSlack3 A₁ A₂ A₃ y
      ue * Ψ e + 2 * coord3 k e * (-Ψ e + ue * Ψk e)
    have hg_c : Continuous g :=
      (hc_sl.mul (hΨ.comp hc_ec)).add
        (((continuous_const.mul ((continuous_coord3_k k).comp hc_ec))).mul
          (((hΨ.comp hc_ec).neg).add (hc_sl.mul (hΨk.comp hc_ec))))
    exact exists_bound_of_piecewise_ball3 hR hg_c
      (fun y _ => by
        dsimp only [truncEllDrift1D_3, g]
        by_cases hue : 0 < ellSlack3 A₁ A₂ A₃ y <;> simp [hue])
      (fun y hy => by
        have hsl : ¬ (0 < ellSlack3 A₁ A₂ A₃ y) := by
          intro hp; have := normSq3_le_of_ellSlack3_nonneg hA₁ hA₂ hA₃ hp.le; dsimp [R] at hy; linarith
        unfold truncEllDrift1D_3; simp [hsl])
  deriv_U y hy := by
    have hne := ellSlack3_ne_zero_of_not_surface hsurf hy
    fin_cases k
    · change HasDerivAt (fun s => truncEllDrift1_3 ⟨0, by decide⟩ A₁ A₂ A₃ Ψ (s, y.2.1, y.2.2))
        (truncEllDrift1D_3 ⟨0, by decide⟩ A₁ A₂ A₃ Ψ Ψk y) y.1
      have h1d := hasDerivAt_1d_drift1
        (c := (1 / A₁) ^ 2) (rest := y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) (x := y.1)
        (g := fun e1 => Ψ (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (gx := fun e1 => Ψk (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (fun e1 => hdk (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← add_assoc])
      refine (h1d.congr_of_eventuallyEq (Eventually.of_forall (fun s => ?_))).congr_deriv ?_
      · unfold truncEllDrift1_3 ellSlack3 ellCoord3 coord3; dsimp only; rw [add_assoc]; rfl
      · unfold truncEllDrift1D_3 ellSlack3 ellCoord3 coord3; dsimp only; rw [add_assoc]; rfl
    · change HasDerivAt (fun s => truncEllDrift1_3 ⟨1, by decide⟩ A₁ A₂ A₃ Ψ (y.1, s, y.2.2))
        (truncEllDrift1D_3 ⟨1, by decide⟩ A₁ A₂ A₃ Ψ Ψk y) y.2.1
      have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
          y.2.1 ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) := by ring
      have h1d := hasDerivAt_1d_drift1
        (c := (1 / A₂) ^ 2) (rest := y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) (x := y.2.1)
        (g := fun e2 => Ψ (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (gx := fun e2 => Ψk (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (fun e2 => hdk (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← hr])
      refine (h1d.congr_of_eventuallyEq (Eventually.of_forall (fun s => ?_))).congr_deriv ?_
      · unfold truncEllDrift1_3 ellSlack3 ellCoord3 coord3; dsimp only
        have hrs : y.1 ^ 2 * (1 / A₁) ^ 2 + s ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
            s ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) := by ring
        rw [hrs]; rfl
      · unfold truncEllDrift1D_3 ellSlack3 ellCoord3 coord3; dsimp only; rw [hr]; rfl
    · change HasDerivAt (fun s => truncEllDrift1_3 ⟨2, by decide⟩ A₁ A₂ A₃ Ψ (y.1, y.2.1, s))
        (truncEllDrift1D_3 ⟨2, by decide⟩ A₁ A₂ A₃ Ψ Ψk y) y.2.2
      have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
          y.2.2 ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) := by ring
      have h1d := hasDerivAt_1d_drift1
        (c := (1 / A₃) ^ 2) (rest := y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) (x := y.2.2)
        (g := fun e3 => Ψ (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
        (gx := fun e3 => Ψk (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
        (fun e3 => hdk (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
        (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← hr])
      refine (h1d.congr_of_eventuallyEq (Eventually.of_forall (fun s => ?_))).congr_deriv ?_
      · unfold truncEllDrift1_3 ellSlack3 ellCoord3 coord3; dsimp only
        have hrs : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + s ^ 2 * (1 / A₃) ^ 2 =
            s ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) := by ring
        rw [hrs]; rfl
      · unfold truncEllDrift1D_3 ellSlack3 ellCoord3 coord3; dsimp only; rw [hr]; rfl

def truncEllDrift2Piece3 (k : Fin 3) (R₁ R₂ R₃ A₁ A₂ A₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hsurf : (A₁ = 1 ∧ A₂ = 1 ∧ A₃ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂ ∧ A₃ = R₃))
    (Ψ Ψk : Space3 → ℝ) (hΨ : Continuous Ψ) (hΨk : Continuous Ψk)
    (hdk : ∀ e : Space3,
      match k.val with
      | 0 => HasDerivAt (fun s => Ψ (s, e.2.1, e.2.2)) (Ψk e) e.1
      | 1 => HasDerivAt (fun s => Ψ (e.1, s, e.2.2)) (Ψk e) e.2.1
      | _ => HasDerivAt (fun s => Ψ (e.1, e.2.1, s)) (Ψk e) e.2.2) :
    DriftPiece3 k R₁ R₂ R₃ where
  U := truncEllDrift2_3 k A₁ A₂ A₃ Ψ
  dU := truncEllDrift2D_3 k A₁ A₂ A₃ Ψ Ψk
  cont_U :=
    ((continuous_coord3_k k).mul (contDiff_posPartSq3.continuous.comp (contDiff_ellSlack3 A₁ A₂ A₃).continuous)).mul
      (hΨ.comp (contDiff_ellCoord3 A₁ A₂ A₃).continuous)
  U_bdd := by
    let R : ℝ := A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2
    have hR : 0 ≤ R := by dsimp [R]; positivity
    exact exists_bound_of_continuous_zero_outside3 hR
      (((continuous_coord3_k k).mul (contDiff_posPartSq3.continuous.comp (contDiff_ellSlack3 A₁ A₂ A₃).continuous)).mul
        (hΨ.comp (contDiff_ellCoord3 A₁ A₂ A₃).continuous))
      (fun y hy => by
        have hsl : ellSlack3 A₁ A₂ A₃ y < 0 := by
          by_contra hnn; push Not at hnn; linarith [normSq3_le_of_ellSlack3_nonneg hA₁ hA₂ hA₃ hnn]
        unfold truncEllDrift2_3; rw [posPartSq3_eq_zero_of_nonpos hsl.le]; ring)
  meas_dU := by
    unfold truncEllDrift2D_3
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    exact aestronglyMeasurable_if_ellSlack3_pos A₁ A₂ A₃
      (((hc_sl.pow 2).mul (hΨ.comp hc_ec)).add
        (((continuous_const.mul ((continuous_coord3_k k).comp hc_ec))).mul
          ((((continuous_const.mul hc_sl).mul (hΨ.comp hc_ec))).add
            ((hc_sl.pow 2).mul (hΨk.comp hc_ec)))))
  dU_bdd := by
    let R : ℝ := A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hc_ec := (contDiff_ellCoord3 A₁ A₂ A₃).continuous
    have hc_sl := (contDiff_ellSlack3 A₁ A₂ A₃).continuous
    let g : Space3 → ℝ := fun y =>
      let e := ellCoord3 A₁ A₂ A₃ y
      let ue := ellSlack3 A₁ A₂ A₃ y
      ue ^ 2 * Ψ e + 2 * coord3 k e * ((-2 * ue) * Ψ e + ue ^ 2 * Ψk e)
    have hg_c : Continuous g :=
      ((hc_sl.pow 2).mul (hΨ.comp hc_ec)).add
        (((continuous_const.mul ((continuous_coord3_k k).comp hc_ec))).mul
          ((((continuous_const.mul hc_sl).mul (hΨ.comp hc_ec))).add
            ((hc_sl.pow 2).mul (hΨk.comp hc_ec))))
    exact exists_bound_of_piecewise_ball3 hR hg_c
      (fun y _ => by
        dsimp only [truncEllDrift2D_3, g]
        by_cases hue : 0 < ellSlack3 A₁ A₂ A₃ y <;> simp [hue])
      (fun y hy => by
        have hsl : ¬ (0 < ellSlack3 A₁ A₂ A₃ y) := by
          intro hp; have := normSq3_le_of_ellSlack3_nonneg hA₁ hA₂ hA₃ hp.le; dsimp [R] at hy; linarith
        unfold truncEllDrift2D_3; simp [hsl])
  deriv_U y hy := by
    have hne := ellSlack3_ne_zero_of_not_surface hsurf hy
    fin_cases k
    · change HasDerivAt (fun s => truncEllDrift2_3 ⟨0, by decide⟩ A₁ A₂ A₃ Ψ (s, y.2.1, y.2.2))
        (truncEllDrift2D_3 ⟨0, by decide⟩ A₁ A₂ A₃ Ψ Ψk y) y.1
      have h1d := hasDerivAt_1d_drift2
        (c := (1 / A₁) ^ 2) (rest := y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) (x := y.1)
        (g := fun e1 => Ψ (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (gx := fun e1 => Ψk (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (fun e1 => hdk (e1, y.2.1 ^ 2 * (1 / A₂) ^ 2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← add_assoc])
      refine (h1d.congr_of_eventuallyEq (Eventually.of_forall (fun s => ?_))).congr_deriv ?_
      · unfold truncEllDrift2_3 ellSlack3 ellCoord3 coord3; dsimp only; rw [add_assoc]; rfl
      · unfold truncEllDrift2D_3 ellSlack3 ellCoord3 coord3; dsimp only; rw [add_assoc]; rfl
    · change HasDerivAt (fun s => truncEllDrift2_3 ⟨1, by decide⟩ A₁ A₂ A₃ Ψ (y.1, s, y.2.2))
        (truncEllDrift2D_3 ⟨1, by decide⟩ A₁ A₂ A₃ Ψ Ψk y) y.2.1
      have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
          y.2.1 ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) := by ring
      have h1d := hasDerivAt_1d_drift2
        (c := (1 / A₂) ^ 2) (rest := y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) (x := y.2.1)
        (g := fun e2 => Ψ (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (gx := fun e2 => Ψk (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (fun e2 => hdk (y.1 ^ 2 * (1 / A₁) ^ 2, e2, y.2.2 ^ 2 * (1 / A₃) ^ 2))
        (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← hr])
      refine (h1d.congr_of_eventuallyEq (Eventually.of_forall (fun s => ?_))).congr_deriv ?_
      · unfold truncEllDrift2_3 ellSlack3 ellCoord3 coord3; dsimp only
        have hrs : y.1 ^ 2 * (1 / A₁) ^ 2 + s ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
            s ^ 2 * (1 / A₂) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2) := by ring
        rw [hrs]; rfl
      · unfold truncEllDrift2D_3 ellSlack3 ellCoord3 coord3; dsimp only; rw [hr]; rfl
    · change HasDerivAt (fun s => truncEllDrift2_3 ⟨2, by decide⟩ A₁ A₂ A₃ Ψ (y.1, y.2.1, s))
        (truncEllDrift2D_3 ⟨2, by decide⟩ A₁ A₂ A₃ Ψ Ψk y) y.2.2
      have hr : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + y.2.2 ^ 2 * (1 / A₃) ^ 2 =
          y.2.2 ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) := by ring
      have h1d := hasDerivAt_1d_drift2
        (c := (1 / A₃) ^ 2) (rest := y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) (x := y.2.2)
        (g := fun e3 => Ψ (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
        (gx := fun e3 => Ψk (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
        (fun e3 => hdk (y.1 ^ 2 * (1 / A₁) ^ 2, y.2.1 ^ 2 * (1 / A₂) ^ 2, e3))
        (by unfold ellSlack3 ellCoord3 at hne; dsimp only at hne; rwa [← hr])
      refine (h1d.congr_of_eventuallyEq (Eventually.of_forall (fun s => ?_))).congr_deriv ?_
      · unfold truncEllDrift2_3 ellSlack3 ellCoord3 coord3; dsimp only
        have hrs : y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2 + s ^ 2 * (1 / A₃) ^ 2 =
            s ^ 2 * (1 / A₃) ^ 2 + (y.1 ^ 2 * (1 / A₁) ^ 2 + y.2.1 ^ 2 * (1 / A₂) ^ 2) := by ring
        rw [hrs]; rfl
      · unfold truncEllDrift2D_3 ellSlack3 ellCoord3 coord3; dsimp only; rw [hr]; rfl

def truncPoly3Drift1Piece3 (k : Fin 3) (R₁ R₂ R₃ A₁ A₂ A₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hsurf : (A₁ = 1 ∧ A₂ = 1 ∧ A₃ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂ ∧ A₃ = R₃))
    (off : ℕ) (cs : Array ℤ) (denom : ℝ) : DriftPiece3 k R₁ R₂ R₃ :=
  truncEllDrift1Piece3 k R₁ R₂ R₃ A₁ A₂ A₃ hA₁ hA₂ hA₃ hsurf
    (poly3DP off cs denom) (poly3DDk k off cs denom)
    (contDiff_poly3DP off cs denom).continuous
    (by
      fin_cases k
      · exact (contDiff_poly3DD1 off cs denom).continuous
      · exact (contDiff_poly3DD2 off cs denom).continuous
      · exact (contDiff_poly3DD3 off cs denom).continuous)
    (fun e => by
      fin_cases k
      · exact hasDerivAt_poly3DP_1 off cs denom e
      · exact hasDerivAt_poly3DP_2 off cs denom e
      · exact hasDerivAt_poly3DP_3 off cs denom e)

def truncPoly3Drift2Piece3 (k : Fin 3) (R₁ R₂ R₃ A₁ A₂ A₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃)
    (hsurf : (A₁ = 1 ∧ A₂ = 1 ∧ A₃ = 1) ∨ (A₁ = R₁ ∧ A₂ = R₂ ∧ A₃ = R₃))
    (off : ℕ) (cs : Array ℤ) (denom : ℝ) : DriftPiece3 k R₁ R₂ R₃ :=
  truncEllDrift2Piece3 k R₁ R₂ R₃ A₁ A₂ A₃ hA₁ hA₂ hA₃ hsurf
    (poly3DP off cs denom) (poly3DDk k off cs denom)
    (contDiff_poly3DP off cs denom).continuous
    (by
      fin_cases k
      · exact (contDiff_poly3DD1 off cs denom).continuous
      · exact (contDiff_poly3DD2 off cs denom).continuous
      · exact (contDiff_poly3DD3 off cs denom).continuous)
    (fun e => by
      fin_cases k
      · exact hasDerivAt_poly3DP_1 off cs denom e
      · exact hasDerivAt_poly3DP_2 off cs denom e
      · exact hasDerivAt_poly3DP_3 off cs denom e)

/-! ## 4. 3D Spherical-Bessel ODE Identities, Hadamard Clamped Pack, and Base Pieces -/

def clamp01_3 (t : ℝ) : ℝ := max 0 (min t 1)

lemma continuous_clamp01_3 : Continuous clamp01_3 :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clamp01_3_mem_Icc (t : ℝ) : clamp01_3 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp01_3_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : clamp01_3 t = t := by
  unfold clamp01_3; rw [min_eq_left ht1, max_eq_right ht0]

lemma hasDerivAt_besselP3 {t : ℝ} (ht : t < 1) :
    HasDerivAt besselP3 (besselPD1_3 t) t := by
  unfold besselP3 besselPD1_3
  have hD : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
  have hγ : abLimitGamma3 ≠ 0 := ne_of_gt abLimitGamma3_pos
  have hdN := (contDiff_abNum3.differentiable (by simp) t).hasDerivAt
  have hdD := ((contDiff_abDen3.differentiable (by simp) t).hasDerivAt).const_mul abLimitGamma3
  refine (hdN.div hdD (mul_ne_zero hγ hD)).congr_deriv ?_
  field_simp [hγ, hD]

lemma hasDerivAt_besselPD1_3 {t : ℝ} (ht : t < 1) :
    HasDerivAt besselPD1_3 (besselPD2_3 t) t := by
  unfold besselPD1_3 besselPD2_3
  have hD : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
  have hγ : abLimitGamma3 ≠ 0 := ne_of_gt abLimitGamma3_pos
  have hdN := (contDiff_abNum3.differentiable (by simp) t).hasDerivAt
  have hdN2 := ((contDiff_top_deriv3 contDiff_abNum3).differentiable (by simp) t).hasDerivAt
  have hdD := (contDiff_abDen3.differentiable (by simp) t).hasDerivAt
  have hdD2 := ((contDiff_top_deriv3 contDiff_abDen3).differentiable (by simp) t).hasDerivAt
  have hnum := (hdN2.mul hdD).sub (hdN.mul hdD2)
  have hden := (hdD.pow 2).const_mul abLimitGamma3
  refine (hnum.div hden (mul_ne_zero hγ (pow_ne_zero 2 hD))).congr_deriv ?_
  dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp [hγ, hD]; ring

lemma hasDerivAt_besselU0_3 {t : ℝ} (ht : t < 1) :
    HasDerivAt besselU0_3 (besselU0D1_3 t) t := by
  have hD : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
  have hev : besselU0_3 =ᶠ[𝓝 t]
      fun s : ℝ => (1 - s * (besselP3 s) ^ 2) * (deriv abDen3 s / abDen3 s) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs' : s < 1 := hs
    have hu : 1 - s ≠ 0 := ne_of_gt (by linarith)
    unfold besselU0_3 besselK0_3 besselHw0_3 besselF3
    field_simp [hu]
  have hp := hasDerivAt_besselP3 ht
  have hg : HasDerivAt (fun s : ℝ => 1 - s * (besselP3 s) ^ 2)
      (-(besselP3 t) ^ 2 - 2 * t * besselP3 t * besselPD1_3 t) t := by
    have h1 := ((hasDerivAt_id' t).mul (hp.pow 2)).const_sub (1 : ℝ)
    change HasDerivAt (fun s : ℝ => 1 - s * (besselP3 s) ^ 2) _ t at h1
    exact h1.congr_deriv (by dsimp only [Pi.pow_apply]; ring)
  have hdD := (contDiff_abDen3.differentiable (by simp) t).hasDerivAt
  have hdD2 := ((contDiff_top_deriv3 contDiff_abDen3).differentiable (by simp) t).hasDerivAt
  have hq : HasDerivAt (fun s : ℝ => deriv abDen3 s / abDen3 s)
      ((deriv (deriv abDen3) t * abDen3 t - (deriv abDen3 t) ^ 2) / (abDen3 t) ^ 2) t :=
    (hdD2.div hdD hD).congr_deriv (by ring)
  exact ((hg.mul hq).congr_deriv (by unfold besselU0D1_3; ring)).congr_of_eventuallyEq hev

lemma besselHw0_3_pos {t : ℝ} (ht : t < 1) : 0 < besselHw0_3 t := by
  unfold besselHw0_3
  have hu : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
  refine div_pos ?_ hu
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hnp : t * (besselP3 t) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht0) (sq_nonneg _)
    linarith
  · have hrad : t * (besselP3 t) ^ 2 = abRadSq3 t := by
      unfold abRadSq3 abProfile3 besselP3
      simp only [ht, ↓reduceIte]
    rw [hrad]
    linarith [abRadSq3_lt_one ht0 ht]

/-- 3D quotient ODE:
`4 t p''(t) + (8 t D'(t) / D(t) + 10) p'(t) + (4 D'(t) / D(t) + Δ₃) p(t) = 0` for `t < 1`. -/
lemma besselP3_ode {t : ℝ} (ht : t < 1) :
    4 * t * besselPD2_3 t + (8 * t * (deriv abDen3 t / abDen3 t) + 10) * besselPD1_3 t +
      (4 * (deriv abDen3 t / abDen3 t) + ppwDelta3) * besselP3 t = 0 := by
  have hD : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
  have hγ : abLimitGamma3 ≠ 0 := ne_of_gt abLimitGamma3_pos
  have hodeD := abDen3_ode t
  have hodeN := abNum3_ode t
  unfold besselP3 besselPD1_3 besselPD2_3 ppwDelta3
  apply mul_left_cancel₀ (mul_ne_zero hγ (pow_ne_zero 3 hD))
  simp only [mul_zero]
  field_simp [hγ, hD]
  linear_combination (abDen3 t) ^ 2 * hodeN - abNum3 t * abDen3 t * hodeD

/-- Exact 3D isotropic (`a_k = 1`, `c_k = 0`) Barta identity on `{t < 1}`:
`W_{iso}(t) = π² (1 - t)² H_{w₀}(t) + (3 w₀'(t) + 2 t w₀''(t)) + (6 u₀(t) + 4 t u₀'(t)) + 4 t K₀(t)² / H_{w₀}(t)`. -/
lemma besselW0_3_eq_isotropic_barta {t : ℝ} (ht : t < 1) :
    besselW0_3 t =
      Real.pi ^ 2 * ((1 - t) ^ 2 * besselHw0_3 t) +
      (3 * besselGp3 t + 2 * t * besselGpp3 t) +
      (6 * besselU0_3 t + 4 * t * besselU0D1_3 t) +
      4 * t * (besselK0_3 t) ^ 2 / besselHw0_3 t := by
  have hD : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
  have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
  have hHw : besselHw0_3 t ≠ 0 := ne_of_gt (besselHw0_3_pos ht)
  have hodeD := abDen3_ode t
  have hodeP := besselP3_ode ht
  have hK : 4 * t * (besselK0_3 t) ^ 2 / besselHw0_3 t =
      4 * t * (1 - t * (besselP3 t) ^ 2) * (deriv abDen3 t / abDen3 t) ^ 2 := by
    unfold besselK0_3
    have h1 : 4 * t * (besselHw0_3 t * besselF3 t) ^ 2 / besselHw0_3 t =
        4 * t * besselHw0_3 t * (besselF3 t) ^ 2 := by field_simp [hHw]
    rw [h1]; unfold besselHw0_3 besselF3; field_simp [hu, hD]
  rw [hK]
  have hw : (1 - t) ^ 2 * besselHw0_3 t = 1 - t * (besselP3 t) ^ 2 := by
    unfold besselHw0_3; field_simp [hu]
  have hu0 : besselU0_3 t = (1 - t * (besselP3 t) ^ 2) * (deriv abDen3 t / abDen3 t) := by
    unfold besselU0_3 besselK0_3 besselHw0_3 besselF3; field_simp [hu]
  rw [hw, hu0]
  unfold besselW0_3 besselGp3 besselGpp3 besselU0D1_3
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  have hP_poly :
      4 * t ^ 2 * besselP3 t * (abDen3 t) ^ 2 * besselPD2_3 t +
      t * besselP3 t * abDen3 t * (8 * t * deriv abDen3 t + 10 * abDen3 t) * besselPD1_3 t +
      t * (besselP3 t) ^ 2 * abDen3 t * (4 * deriv abDen3 t + ppwDelta3 * abDen3 t) = 0 := by
    have heq : t * besselP3 t * (abDen3 t) ^ 2 *
        (4 * t * besselPD2_3 t + (8 * t * (deriv abDen3 t / abDen3 t) + 10) * besselPD1_3 t +
          (4 * (deriv abDen3 t / abDen3 t) + ppwDelta3) * besselP3 t) =
      4 * t ^ 2 * besselP3 t * (abDen3 t) ^ 2 * besselPD2_3 t +
        t * besselP3 t * abDen3 t * (8 * t * deriv abDen3 t + 10 * abDen3 t) * besselPD1_3 t +
        t * (besselP3 t) ^ 2 * abDen3 t * (4 * deriv abDen3 t + ppwDelta3 * abDen3 t) := by
      field_simp [hD]
    rw [← heq, hodeP, mul_zero]
  field_simp [hD]
  linear_combination hP_poly - (1 - t * (besselP3 t) ^ 2) * abDen3 t * hodeD

/-- Exact ODE collapse of `besselS0_3`:
`besselS0_3 t = 6 p(t) p'(t) + 4 (1 - t) H_{w₀}(t) V_{0,aniso,u}(t)` for all `t < 1`. -/
lemma besselS0_3_eq {t : ℝ} (ht : t < 1) :
    besselS0_3 t =
      6 * besselP3 t * besselPD1_3 t + 4 * (1 - t) * besselHw0_3 t * besselV0AnisoU3 t := by
  have hD : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
  have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
  have hodeP := besselP3_ode ht
  have hK : 4 * besselHw0_3 t * (besselF3 t) ^ 2 =
      4 * (1 - t * (besselP3 t) ^ 2) * (deriv abDen3 t / abDen3 t) ^ 2 := by
    unfold besselHw0_3 besselF3; field_simp [hu, hD]
  have hV : 4 * (1 - t) * besselHw0_3 t * besselV0AnisoU3 t =
      4 * (1 - t * (besselP3 t) ^ 2) * (deriv (deriv abDen3) t / abDen3 t) := by
    unfold besselHw0_3 besselV0AnisoU3; field_simp [hu]
  unfold besselS0_3
  rw [hK, hV]
  unfold besselGpp3 besselU0D1_3
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  have hP_poly :
      4 * t * besselP3 t * (abDen3 t) ^ 2 * besselPD2_3 t +
      besselP3 t * abDen3 t * (8 * t * deriv abDen3 t + 10 * abDen3 t) * besselPD1_3 t +
      (besselP3 t) ^ 2 * abDen3 t * (4 * deriv abDen3 t + ppwDelta3 * abDen3 t) = 0 := by
    have heq : besselP3 t * (abDen3 t) ^ 2 *
        (4 * t * besselPD2_3 t + (8 * t * (deriv abDen3 t / abDen3 t) + 10) * besselPD1_3 t +
          (4 * (deriv abDen3 t / abDen3 t) + ppwDelta3) * besselP3 t) =
      4 * t * besselP3 t * (abDen3 t) ^ 2 * besselPD2_3 t +
        besselP3 t * abDen3 t * (8 * t * deriv abDen3 t + 10 * abDen3 t) * besselPD1_3 t +
        (besselP3 t) ^ 2 * abDen3 t * (4 * deriv abDen3 t + ppwDelta3 * abDen3 t) := by
      field_simp [hD]
    rw [← heq, hodeP, mul_zero]
  field_simp [hD]
  linear_combination -hP_poly

lemma piSq_mul_uSq_eq3 {t : ℝ} (ht : t < 1) :
    Real.pi ^ 2 * (1 - t) ^ 2 =
      -6 * (1 - t) * besselF3 t - 4 * t * (1 - t) * besselV0AnisoU3 t := by
  have hD : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
  have hode := abDen3_ode t
  unfold besselF3 besselV0AnisoU3
  apply mul_right_cancel₀ hD
  calc
    Real.pi ^ 2 * (1 - t) ^ 2 * abDen3 t
        = (1 - t) ^ 2 * (4 * t * deriv (deriv abDen3) t + 6 * deriv abDen3 t +
            Real.pi ^ 2 * abDen3 t) -
          6 * (1 - t) ^ 2 * deriv abDen3 t -
          4 * t * (1 - t) ^ 2 * deriv (deriv abDen3) t := by ring
    _ = -6 * (1 - t) ^ 2 * deriv abDen3 t - 4 * t * (1 - t) ^ 2 * deriv (deriv abDen3) t := by
        rw [hode, mul_zero, zero_sub]; ring
    _ = (-6 * (1 - t) * ((1 - t) * deriv abDen3 t / abDen3 t) -
          4 * t * (1 - t) * ((1 - t) * (deriv (deriv abDen3) t / abDen3 t))) * abDen3 t := by
        field_simp [hD]

lemma hasDerivAt_mul_besselF3 {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ => (1 - s) * besselF3 s)
      (-2 * besselF3 t + (1 - t) * besselV0AnisoU3 t - (besselF3 t) ^ 2) t := by
  have hD : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
  have hdD := (contDiff_abDen3.differentiable (by simp) t).hasDerivAt
  have hdD2 := ((contDiff_top_deriv3 contDiff_abDen3).differentiable (by simp) t).hasDerivAt
  have hu : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
    have h1 := ((hasDerivAt_id' t).const_sub (1 : ℝ)).pow 2
    change HasDerivAt (fun s : ℝ => (1 - s) ^ 2) _ t at h1
    exact h1.congr_deriv (by ring)
  have hq : HasDerivAt (fun s : ℝ => deriv abDen3 s / abDen3 s)
      ((deriv (deriv abDen3) t * abDen3 t - (deriv abDen3 t) ^ 2) / (abDen3 t) ^ 2) t :=
    (hdD2.div hdD hD).congr_deriv (by ring)
  have heq : (fun s : ℝ => (1 - s) * besselF3 s) =
      fun s => (1 - s) ^ 2 * (deriv abDen3 s / abDen3 s) := by
    ext s; unfold besselF3; ring
  rw [heq]
  refine (hu.mul hq).congr_deriv ?_
  unfold besselF3 besselV0AnisoU3
  field_simp [hD]; ring

/-- Packaged globally continuous 3D radial extensions on `ℝ` agreeing on `[0, 1)` with all
spherical-Bessel quotients and Regime-I radial profiles (`regime1KB3`, `deriv (regime1B3 R1)`). -/
structure ClampedBesselPack3 (R1 : Regime1Data3D) where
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
    gp_c t = besselGp3 t ∧
    gpp_c t = besselGpp3 t ∧
    Hw0_c t = besselHw0_3 t ∧
    F_c t = besselF3 t ∧
    V0_c t = besselV0AnisoU3 t ∧
    K0_c t = besselK0_3 t ∧
    U0D1_c t = besselU0D1_3 t ∧
    KB_c t = regime1KB3 R1 t ∧
    Bd_c t = deriv (regime1B3 R1) t
  hasDerivAt_B : ∀ t < (1 : ℝ), HasDerivAt (regime1B3 R1) (deriv (regime1B3 R1) t) t

lemma exists_clampedBesselPack3 (R1 : Regime1Data3D) : Nonempty (ClampedBesselPack3 R1) := by
  obtain ⟨N_t, hN_cd, hN1, hdN1, hN_eq⟩ := contDiff_hadamard_global3 contDiff_abNum3 abNum3_one
  obtain ⟨D_t, hD_cd, hD1, hdD1, hD_eq⟩ := contDiff_hadamard_global3 contDiff_abDen3 abDen3_one
  have hγ : abLimitGamma3 ≠ 0 := ne_of_gt abLimitGamma3_pos
  have hD1_val : D_t 1 = -1 := by rw [hD1, deriv_abDen3_one]
  have hN1_val : N_t 1 = -abLimitGamma3 := by rw [hN1, deriv_abNum3_one]
  have hdD1_val : deriv D_t 1 = 3 / 4 := by rw [hdD1, second_deriv_abDen3_one]; ring
  have hdN1_val : deriv N_t 1 = (5 / 4 : ℝ) * abLimitGamma3 := by
    rw [hdN1, second_deriv_abNum3_one]; ring
  have hD_ne_le : ∀ t ≤ (1 : ℝ), D_t t ≠ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [hD1_val]; norm_num
    · intro h0
      have hab : abDen3 t = 0 := by rw [hD_eq t, h0, mul_zero]
      exact ne_of_gt (abDen3_pos_of_lt_one hlt) hab
  let num_g : ℝ → ℝ := fun t => abLimitGamma3 ^ 2 * (D_t t) ^ 2 - t * (N_t t) ^ 2
  have hng_cd : ContDiff ℝ (⊤ : ℕ∞) num_g :=
    (contDiff_const.mul (hD_cd.pow 2)).sub (contDiff_id.mul (hN_cd.pow 2))
  have hng1 : num_g 1 = 0 := by dsimp [num_g]; rw [hN1_val, hD1_val]; ring
  have hdng : ∀ t : ℝ, HasDerivAt num_g
      (2 * abLimitGamma3 ^ 2 * D_t t * deriv D_t t -
        (N_t t) ^ 2 - 2 * t * N_t t * deriv N_t t) t := by
    intro t
    have h1 := ((hD_cd.differentiable (by simp) t).hasDerivAt.pow 2).const_mul (abLimitGamma3 ^ 2)
    have h2 := (hasDerivAt_id' t).mul ((hN_cd.differentiable (by simp) t).hasDerivAt.pow 2)
    change HasDerivAt num_g _ t
    exact (h1.sub h2).congr_deriv (by dsimp only [Pi.pow_apply]; ring)
  have hdng1 : deriv num_g 1 = 0 := by
    rw [(hdng 1).deriv, hN1_val, hD1_val, hdN1_val, hdD1_val]; ring
  obtain ⟨g1_t, hg1_cd, hg1_1, _, hg1_eq⟩ := contDiff_hadamard_global3 hng_cd hng1
  have hg1_zero : g1_t 1 = 0 := by rw [hg1_1, hdng1]
  obtain ⟨rw_t, hrw_cd, _, _, hrw_eq⟩ := contDiff_hadamard_global3 hg1_cd hg1_zero
  let p_r : ℝ → ℝ := fun t => N_t t / (abLimitGamma3 * D_t t)
  let pd1_r : ℝ → ℝ := fun t =>
    (deriv N_t t * D_t t - N_t t * deriv D_t t) / (abLimitGamma3 * (D_t t) ^ 2)
  let pd2_r : ℝ → ℝ := fun t =>
    ((deriv (deriv N_t) t * D_t t - N_t t * deriv (deriv D_t) t) * D_t t -
      2 * (deriv N_t t * D_t t - N_t t * deriv D_t t) * deriv D_t t) /
      (abLimitGamma3 * (D_t t) ^ 3)
  let gp_r : ℝ → ℝ := fun t => -(p_r t) ^ 2 - 2 * t * p_r t * pd1_r t
  let gpp_r : ℝ → ℝ := fun t => -4 * p_r t * pd1_r t - 2 * t * ((pd1_r t) ^ 2 + p_r t * pd2_r t)
  let Hw0_r : ℝ → ℝ := fun t => rw_t t / (abLimitGamma3 ^ 2 * (D_t t) ^ 2)
  let F_r : ℝ → ℝ := fun t => -deriv abDen3 t / D_t t
  let V0_r : ℝ → ℝ := fun t => -deriv (deriv abDen3) t / D_t t
  let K0_r : ℝ → ℝ := fun t => Hw0_r t * F_r t
  let K0d_r : ℝ → ℝ := fun t =>
    ((deriv rw_t t * D_t t - 2 * rw_t t * deriv D_t t) / (abLimitGamma3 ^ 2 * (D_t t) ^ 3)) * F_r t +
      Hw0_r t * ((-deriv (deriv abDen3) t * D_t t + deriv abDen3 t * deriv D_t t) / (D_t t) ^ 2)
  let U0D1_s : ℝ → ℝ := fun t => -K0_r t + (1 - t) * K0d_r t
  let den : ℝ := (R1.denom : ℝ)
  let d1 : ℝ := (R1.delta1 : ℝ) / den
  let Badd_num : ℝ → ℝ := fun t =>
    let um := 1 - t
    let u2 := um ^ 2
    let P1 := poly1DP3 R1.cP1 den t
    let P1d := poly1DD1_3 R1.cP1 den t
    let P1dd := poly1DD2_3 R1.cP1 den t
    let g1 := u2 * P1
    let g1p := -2 * um * P1 + u2 * P1d
    let g1pp := 2 * P1 - 4 * um * P1d + u2 * P1dd
    let dPA := um * poly1DP3 R1.cPAs den t
    let dPAp := -poly1DP3 R1.cPAs den t + um * poly1DD1_3 R1.cPAs den t
    let dA := um * dPA
    let dAp := -dPA + um * dPAp
    (Real.pi ^ 2 * g1 + 7 * g1p + 2 * t * g1pp + 5 * dA + 2 * t * dAp) * (D_t t) ^ 2 -
      4 * t * (deriv abDen3 t) ^ 2 * P1 - 4 * t * deriv abDen3 t * D_t t * dPA
  let num_B : ℝ → ℝ := fun t =>
    6 * N_t t * (deriv N_t t * D_t t - N_t t * deriv D_t t) -
      4 * (1 - t) * rw_t t * deriv (deriv abDen3) t +
      abLimitGamma3 ^ 2 * (D_t t) ^ 2 *
        ((-(5 / 2 : ℝ) * (1 - t) + t) * D_t t + 2 * t * deriv abDen3 t) +
      d1 * D_t t *
        (-(N_t t) ^ 2 - (1 / 6 : ℝ) * abLimitGamma3 ^ 2 * D_t t *
          ((5 * (1 - t) - 2 * t) * D_t t - 4 * t * deriv abDen3 t)) +
      abLimitGamma3 ^ 2 * D_t t * Badd_num t
  have hBadd_cd : ContDiff ℝ (⊤ : ℕ∞) Badd_num := by
    dsimp only [Badd_num]
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
    have hp1 := contDiff_poly1DP3 R1.cP1 den
    have hp1d := contDiff_poly1DD1_3 R1.cP1 den
    have hp1dd := contDiff_poly1DD2_3 R1.cP1 den
    have hpas := contDiff_poly1DP3 R1.cPAs den
    have hpasd := contDiff_poly1DD1_3 R1.cPAs den
    have hg1 : ContDiff ℝ (⊤ : ℕ∞) (fun t => (1 - t) ^ 2 * poly1DP3 R1.cP1 den t) := (hu.pow 2).mul hp1
    have hg1p : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => -2 * (1 - t) * poly1DP3 R1.cP1 den t + (1 - t) ^ 2 * poly1DD1_3 R1.cP1 den t) :=
      ((contDiff_const.mul hu).mul hp1).add ((hu.pow 2).mul hp1d)
    have hg1pp : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => 2 * poly1DP3 R1.cP1 den t - 4 * (1 - t) * poly1DD1_3 R1.cP1 den t +
          (1 - t) ^ 2 * poly1DD2_3 R1.cP1 den t) :=
      ((contDiff_const.mul hp1).sub ((contDiff_const.mul hu).mul hp1d)).add ((hu.pow 2).mul hp1dd)
    have hdPA : ContDiff ℝ (⊤ : ℕ∞) (fun t => (1 - t) * poly1DP3 R1.cPAs den t) := hu.mul hpas
    have hdPAp : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => -poly1DP3 R1.cPAs den t + (1 - t) * poly1DD1_3 R1.cPAs den t) :=
      hpas.neg.add (hu.mul hpasd)
    have hdA : ContDiff ℝ (⊤ : ℕ∞) (fun t => (1 - t) * ((1 - t) * poly1DP3 R1.cPAs den t)) := hu.mul hdPA
    have hdAp : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => -((1 - t) * poly1DP3 R1.cPAs den t) +
          (1 - t) * (-poly1DP3 R1.cPAs den t + (1 - t) * poly1DD1_3 R1.cPAs den t)) :=
      hdPA.neg.add (hu.mul hdPAp)
    have hdDen := contDiff_top_deriv3 contDiff_abDen3
    exact (((((((contDiff_const.mul hg1).add (contDiff_const.mul hg1p)).add
      ((contDiff_const.mul contDiff_id).mul hg1pp)).add (contDiff_const.mul hdA)).add
      ((contDiff_const.mul contDiff_id).mul hdAp)).mul (hD_cd.pow 2)).sub
      ((((contDiff_const.mul contDiff_id).mul (hdDen.pow 2)).mul hp1))).sub
      (((((contDiff_const.mul contDiff_id).mul hdDen).mul hD_cd).mul hdPA))
  have hnumB_cd : ContDiff ℝ (⊤ : ℕ∞) num_B := by
    dsimp only [num_B]
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
    have hdDen := contDiff_top_deriv3 contDiff_abDen3
    have hd2Den := contDiff_top_deriv3 hdDen
    have t1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => 6 * N_t t * (deriv N_t t * D_t t - N_t t * deriv D_t t)) :=
      (contDiff_const.mul hN_cd).mul
        (((contDiff_top_deriv3 hN_cd).mul hD_cd).sub (hN_cd.mul (contDiff_top_deriv3 hD_cd)))
    have t2 : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => 4 * (1 - t) * rw_t t * deriv (deriv abDen3) t) :=
      ((contDiff_const.mul hu).mul hrw_cd).mul hd2Den
    have t3 : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => abLimitGamma3 ^ 2 * (D_t t) ^ 2 *
          ((-(5 / 2 : ℝ) * (1 - t) + t) * D_t t + 2 * t * deriv abDen3 t)) :=
      (contDiff_const.mul (hD_cd.pow 2)).mul
        ((((contDiff_const.mul hu).add contDiff_id).mul hD_cd).add
          ((contDiff_const.mul contDiff_id).mul hdDen))
    have t4 : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => d1 * D_t t *
          (-(N_t t) ^ 2 - (1 / 6 : ℝ) * abLimitGamma3 ^ 2 * D_t t *
            ((5 * (1 - t) - 2 * t) * D_t t - 4 * t * deriv abDen3 t))) :=
      (contDiff_const.mul hD_cd).mul
        (((hN_cd.pow 2).neg).sub
          (((contDiff_const.mul hD_cd).mul
            ((((contDiff_const.mul hu).sub (contDiff_const.mul contDiff_id)).mul hD_cd).sub
              ((contDiff_const.mul contDiff_id).mul hdDen)))))
    have t5 : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => abLimitGamma3 ^ 2 * D_t t * Badd_num t) :=
      (contDiff_const.mul hD_cd).mul hBadd_cd
    exact (((t1.sub t2).add t3).add t4).add t5
  have hnumB_1 : num_B 1 = 0 := by
    dsimp only [num_B, Badd_num]
    rw [hN1_val, hD1_val, hdN1_val, hdD1_val, deriv_abDen3_one]
    ring
  obtain ⟨qnb_r, hqnb_cd, _, _, hqnb_eq⟩ := contDiff_hadamard_global3 hnumB_cd hnumB_1
  let KB_r : ℝ → ℝ := fun t => -qnb_r t / (3 * abLimitGamma3 ^ 2 * (D_t t) ^ 3)
  let B_r : ℝ → ℝ := fun t => (1 - t) * KB_r t
  let Bd_r : ℝ → ℝ := fun t =>
    -KB_r t + (1 - t) *
      ((-deriv qnb_r t * D_t t + 3 * qnb_r t * deriv D_t t) /
        (3 * abLimitGamma3 ^ 2 * (D_t t) ^ 4))
  have hp_eq : ∀ t < (1 : ℝ), p_r t = besselP3 t := by
    intro t ht
    have htm1 : t - 1 ≠ 0 := ne_of_lt (by linarith)
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [p_r]; unfold besselP3; rw [hN_eq t, hD_eq t]
    field_simp [hγ, htm1, hDt]
  have hpd1_has : ∀ t < (1 : ℝ), HasDerivAt p_r (pd1_r t) t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [p_r, pd1_r]
    have hdN := (hN_cd.differentiable (by simp) t).hasDerivAt
    have hdD := ((hD_cd.differentiable (by simp) t).hasDerivAt).const_mul abLimitGamma3
    refine (hdN.div hdD (mul_ne_zero hγ hDt)).congr_deriv ?_
    field_simp [hγ, hDt]
  have hpd1_eq : ∀ t < (1 : ℝ), pd1_r t = besselPD1_3 t := by
    intro t ht
    have hev : p_r =ᶠ[𝓝 t] besselP3 := by
      filter_upwards [Iio_mem_nhds ht] with s hs; exact hp_eq s hs
    exact (hpd1_has t ht).unique ((hasDerivAt_besselP3 ht).congr_of_eventuallyEq hev)
  have hpd2_has : ∀ t < (1 : ℝ), HasDerivAt pd1_r (pd2_r t) t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [pd1_r, pd2_r]
    have hdN := (hN_cd.differentiable (by simp) t).hasDerivAt
    have hdN2 := ((contDiff_top_deriv3 hN_cd).differentiable (by simp) t).hasDerivAt
    have hdD := (hD_cd.differentiable (by simp) t).hasDerivAt
    have hdD2 := ((contDiff_top_deriv3 hD_cd).differentiable (by simp) t).hasDerivAt
    refine (((hdN2.mul hdD).sub (hdN.mul hdD2)).div
      ((hdD.pow 2).const_mul abLimitGamma3)
      (mul_ne_zero hγ (pow_ne_zero 2 hDt))).congr_deriv ?_
    dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp [hγ, hDt]; ring
  have hpd2_eq : ∀ t < (1 : ℝ), pd2_r t = besselPD2_3 t := by
    intro t ht
    have hev : pd1_r =ᶠ[𝓝 t] besselPD1_3 := by
      filter_upwards [Iio_mem_nhds ht] with s hs; exact hpd1_eq s hs
    exact (hpd2_has t ht).unique ((hasDerivAt_besselPD1_3 ht).congr_of_eventuallyEq hev)
  have hHw0_eq : ∀ t < (1 : ℝ), Hw0_r t = besselHw0_3 t := by
    intro t ht
    have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    have hng : num_g t = (1 - t) ^ 2 * rw_t t := by
      rw [hg1_eq t, hrw_eq t]; ring
    unfold besselHw0_3; rw [← hp_eq t ht]; dsimp [Hw0_r, p_r]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu)
      (mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 2 hDt)))
    have h1 : (1 - t) ^ 2 * (abLimitGamma3 ^ 2 * D_t t ^ 2) *
        (rw_t t / (abLimitGamma3 ^ 2 * D_t t ^ 2)) = (1 - t) ^ 2 * rw_t t := by
      field_simp [hγ, hDt]
    have h2 : (1 - t) ^ 2 * (abLimitGamma3 ^ 2 * D_t t ^ 2) *
        ((1 - t * (N_t t / (abLimitGamma3 * D_t t)) ^ 2) / (1 - t) ^ 2) = num_g t := by
      dsimp [num_g]; field_simp [hu, hγ, hDt]
    rw [h1, h2, hng]
  have hF_eq : ∀ t < (1 : ℝ), F_r t = besselF3 t := by
    intro t ht
    have htm1 : t - 1 ≠ 0 := ne_of_lt (by linarith)
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [F_r]; unfold besselF3; rw [hD_eq t]
    field_simp [htm1, hDt]; ring
  have hV0_eq : ∀ t < (1 : ℝ), V0_r t = besselV0AnisoU3 t := by
    intro t ht
    have htm1 : t - 1 ≠ 0 := ne_of_lt (by linarith)
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    dsimp [V0_r]; unfold besselV0AnisoU3; rw [hD_eq t]
    field_simp [htm1, hDt]; ring
  have hK0_eq : ∀ t < (1 : ℝ), K0_r t = besselK0_3 t := by
    intro t ht; dsimp [K0_r]; unfold besselK0_3; rw [hHw0_eq t ht, hF_eq t ht]
  have hU0D1_eq : ∀ t < (1 : ℝ), U0D1_s t = besselU0D1_3 t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    have hHw_d : HasDerivAt Hw0_r
        ((deriv rw_t t * D_t t - 2 * rw_t t * deriv D_t t) /
          (abLimitGamma3 ^ 2 * (D_t t) ^ 3)) t := by
      dsimp [Hw0_r]
      have hdrw := (hrw_cd.differentiable (by simp) t).hasDerivAt
      have hdD := (hD_cd.differentiable (by simp) t).hasDerivAt
      refine (hdrw.div ((hdD.pow 2).const_mul (abLimitGamma3 ^ 2))
        (mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 2 hDt))).congr_deriv ?_
      dsimp only [Pi.pow_apply]
      field_simp [hγ, hDt]; ring
    have hF_d : HasDerivAt F_r
        ((-deriv (deriv abDen3) t * D_t t + deriv abDen3 t * deriv D_t t) / (D_t t) ^ 2) t := by
      dsimp [F_r]
      have hdD1' := ((contDiff_top_deriv3 contDiff_abDen3).differentiable (by simp) t).hasDerivAt.neg
      have hdDt := (hD_cd.differentiable (by simp) t).hasDerivAt
      exact (hdD1'.div hdDt hDt).congr_deriv (by dsimp only [Pi.neg_apply]; ring)
    have hu_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hU0_r_d : HasDerivAt (fun s : ℝ => (1 - s) * K0_r s) (U0D1_s t) t := by
      have hm := hu_d.mul (hHw_d.mul hF_d)
      change HasDerivAt (fun s : ℝ => (1 - s) * K0_r s) _ t at hm
      exact hm.congr_deriv (by dsimp [U0D1_s]; ring)
    have hev : (fun s : ℝ => (1 - s) * K0_r s) =ᶠ[𝓝 t] besselU0_3 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      unfold besselU0_3; rw [hK0_eq s hs]
    exact hU0_r_d.unique ((hasDerivAt_besselU0_3 ht).congr_of_eventuallyEq hev)
  have hB_eq : ∀ t < (1 : ℝ), B_r t = regime1B3 R1 t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    unfold regime1B3 besselB0_3 besselBd1_3 regime1BAdd3
    rw [besselS0_3_eq ht, ← hp_eq t ht, ← hpd1_eq t ht, ← hHw0_eq t ht,
      ← hV0_eq t ht, ← hF_eq t ht]
    dsimp [B_r, KB_r, p_r, pd1_r, Hw0_r, V0_r, F_r, d1, den]
    have hnum_eq : -(1 - t) * qnb_r t = num_B t := by rw [hqnb_eq t]; ring
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0)
      (mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 3 hDt)))
    have hl : 3 * (abLimitGamma3 ^ 2 * D_t t ^ 3) *
        ((1 - t) * (-qnb_r t / (3 * abLimitGamma3 ^ 2 * D_t t ^ 3))) =
        -(1 - t) * qnb_r t := by
      field_simp [hγ, hDt]
    rw [hl, hnum_eq]
    dsimp [num_B, Badd_num, d1, den]
    field_simp [hγ, hDt]; ring
  have hKB_eq : ∀ t < (1 : ℝ), KB_r t = regime1KB3 R1 t := by
    intro t ht
    have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
    unfold regime1KB3; rw [← hB_eq t ht]; dsimp [B_r]; field_simp [hu]
  have hB_deriv : ∀ t < (1 : ℝ), HasDerivAt (regime1B3 R1) (Bd_r t) t := by
    intro t ht
    have hDt : D_t t ≠ 0 := hD_ne_le t (le_of_lt ht)
    have hKB_d : HasDerivAt KB_r
        ((-deriv qnb_r t * D_t t + 3 * qnb_r t * deriv D_t t) /
          (3 * abLimitGamma3 ^ 2 * (D_t t) ^ 4)) t := by
      dsimp [KB_r]
      have hdq := (hqnb_cd.differentiable (by simp) t).hasDerivAt.neg
      have hdD := (hD_cd.differentiable (by simp) t).hasDerivAt
      refine (hdq.div ((hdD.pow 3).const_mul (3 * abLimitGamma3 ^ 2))
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hγ)) (pow_ne_zero 3 hDt))).congr_deriv ?_
      dsimp only [Pi.neg_apply, Pi.pow_apply]
      field_simp [hγ, hDt]; ring
    have hu_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hBr_d : HasDerivAt B_r (Bd_r t) t := by
      have hm := hu_d.mul hKB_d
      change HasDerivAt B_r _ t at hm
      exact hm.congr_deriv (by dsimp [Bd_r]; ring)
    have hev : B_r =ᶠ[𝓝 t] regime1B3 R1 := by
      filter_upwards [Iio_mem_nhds ht] with s hs; exact hB_eq s hs
    exact hBr_d.congr_of_eventuallyEq hev.symm
  have hD_cc : ∀ t ∈ Icc (0 : ℝ) 1, D_t t ≠ 0 := fun t ht => hD_ne_le t ht.2
  have hc_Ddiv : ∀ {f : ℝ → ℝ} (k : ℕ), Continuous f →
      Continuous (fun t => f (clamp01_3 t) / (D_t (clamp01_3 t)) ^ k) := by
    intro f k hf
    exact (hf.comp continuous_clamp01_3).div
      ((hD_cd.continuous.comp continuous_clamp01_3).pow k)
      (fun t => pow_ne_zero k (hD_cc _ (clamp01_3_mem_Icc t)))
  have hc_gdiv : ∀ {f : ℝ → ℝ} (c0 : ℝ) (hc0 : c0 ≠ 0) (m k : ℕ), Continuous f →
      Continuous (fun t => f (clamp01_3 t) / (c0 * abLimitGamma3 ^ m * (D_t (clamp01_3 t)) ^ k)) := by
    intro f c0 hc0 m k hf
    exact (hf.comp continuous_clamp01_3).div
      (continuous_const.mul ((hD_cd.continuous.comp continuous_clamp01_3).pow k))
      (fun t => mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero m hγ))
        (pow_ne_zero k (hD_cc _ (clamp01_3_mem_Icc t))))
  have hc_p : Continuous (fun t => p_r (clamp01_3 t)) := by
    simpa [p_r] using hc_gdiv 1 one_ne_zero 1 1 hN_cd.continuous
  have hc_pd1' : Continuous (fun t => pd1_r (clamp01_3 t)) := by
    simpa [pd1_r] using hc_gdiv 1 one_ne_zero 1 2
      (((contDiff_top_deriv3 hN_cd).continuous.mul hD_cd.continuous).sub
        (hN_cd.continuous.mul (contDiff_top_deriv3 hD_cd).continuous))
  have hc_pd2' : Continuous (fun t => pd2_r (clamp01_3 t)) := by
    have hn1 := ((contDiff_top_deriv3 (contDiff_top_deriv3 hN_cd)).continuous.mul hD_cd.continuous).sub
      (hN_cd.continuous.mul (contDiff_top_deriv3 (contDiff_top_deriv3 hD_cd)).continuous)
    have hn2 := ((contDiff_top_deriv3 hN_cd).continuous.mul hD_cd.continuous).sub
      (hN_cd.continuous.mul (contDiff_top_deriv3 hD_cd).continuous)
    simpa [pd2_r] using hc_gdiv 1 one_ne_zero 1 3
      ((hn1.mul hD_cd.continuous).sub ((continuous_const.mul hn2).mul (contDiff_top_deriv3 hD_cd).continuous))
  have hc_gp : Continuous (fun t => gp_r (clamp01_3 t)) :=
    (hc_p.pow 2).neg.sub (((continuous_const.mul continuous_clamp01_3).mul hc_p).mul hc_pd1')
  have hc_gpp : Continuous (fun t => gpp_r (clamp01_3 t)) :=
    ((continuous_const.mul hc_p).mul hc_pd1').sub
      ((continuous_const.mul continuous_clamp01_3).mul ((hc_pd1'.pow 2).add (hc_p.mul hc_pd2')))
  have hc_Hw0 : Continuous (fun t => Hw0_r (clamp01_3 t)) := by
    simpa [Hw0_r] using hc_gdiv 1 one_ne_zero 2 2 hrw_cd.continuous
  have hc_F : Continuous (fun t => F_r (clamp01_3 t)) := by
    simpa [F_r] using hc_Ddiv 1 (contDiff_top_deriv3 contDiff_abDen3).continuous.neg
  have hc_V0 : Continuous (fun t => V0_r (clamp01_3 t)) := by
    simpa [V0_r] using hc_Ddiv 1
      (contDiff_top_deriv3 (contDiff_top_deriv3 contDiff_abDen3)).continuous.neg
  have hc_K0 : Continuous (fun t => K0_r (clamp01_3 t)) := hc_Hw0.mul hc_F
  have hc_K0d : Continuous (fun t => K0d_r (clamp01_3 t)) := by
    have hHwd : Continuous (fun t =>
        (deriv rw_t (clamp01_3 t) * D_t (clamp01_3 t) - 2 * rw_t (clamp01_3 t) * deriv D_t (clamp01_3 t)) /
          (abLimitGamma3 ^ 2 * (D_t (clamp01_3 t)) ^ 3)) := by
      simpa using hc_gdiv 1 one_ne_zero 2 3
        (((contDiff_top_deriv3 hrw_cd).continuous.mul hD_cd.continuous).sub
          (((continuous_const (y := (2 : ℝ))).mul hrw_cd.continuous).mul
            (contDiff_top_deriv3 hD_cd).continuous))
    have hFd := hc_Ddiv 2
      (((contDiff_top_deriv3 (contDiff_top_deriv3 contDiff_abDen3)).continuous.neg.mul hD_cd.continuous).add
        ((contDiff_top_deriv3 contDiff_abDen3).continuous.mul (contDiff_top_deriv3 hD_cd).continuous))
    exact (hHwd.mul hc_F).add (hc_Hw0.mul hFd)
  have hc_U0D1 : Continuous (fun t => U0D1_s (clamp01_3 t)) :=
    hc_K0.neg.add (((continuous_const (y := (1 : ℝ))).sub continuous_clamp01_3).mul hc_K0d)
  have hc_KB : Continuous (fun t => KB_r (clamp01_3 t)) := by
    simpa [KB_r] using hc_gdiv 3 (by norm_num) 2 3 hqnb_cd.continuous.neg
  have hc_Bd : Continuous (fun t => Bd_r (clamp01_3 t)) := by
    have hKBd := hc_gdiv 3 (by norm_num) 2 4
      (((contDiff_top_deriv3 hqnb_cd).continuous.neg.mul hD_cd.continuous).add
        (((continuous_const (y := (3 : ℝ))).mul hqnb_cd.continuous).mul
          (contDiff_top_deriv3 hD_cd).continuous))
    exact hc_KB.neg.add (((continuous_const (y := (1 : ℝ))).sub continuous_clamp01_3).mul hKBd)
  refine ⟨{
    gp_c := fun t => gp_r (clamp01_3 t)
    gpp_c := fun t => gpp_r (clamp01_3 t)
    Hw0_c := fun t => Hw0_r (clamp01_3 t)
    F_c := fun t => F_r (clamp01_3 t)
    V0_c := fun t => V0_r (clamp01_3 t)
    K0_c := fun t => K0_r (clamp01_3 t)
    U0D1_c := fun t => U0D1_s (clamp01_3 t)
    KB_c := fun t => KB_r (clamp01_3 t)
    Bd_c := fun t => Bd_r (clamp01_3 t)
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
      have hc : clamp01_3 t = t := clamp01_3_eq_self ht.1 (le_of_lt ht.2)
      rw [hc]
      refine ⟨?_, ?_, hHw0_eq t ht.2, hF_eq t ht.2, hV0_eq t ht.2,
        hK0_eq t ht.2, hU0D1_eq t ht.2, hKB_eq t ht.2, (hB_deriv t ht.2).deriv.symm⟩
      · dsimp [gp_r]; unfold besselGp3; rw [hp_eq t ht.2, hpd1_eq t ht.2]
      · dsimp [gpp_r]; unfold besselGpp3; rw [hp_eq t ht.2, hpd1_eq t ht.2, hpd2_eq t ht.2]
    hasDerivAt_B := fun t ht => by
      have hd := hB_deriv t ht
      rwa [← hd.deriv] at hd
  }⟩

/-! ## 5. Base Spherical-Bessel Weight/Drift Pieces, Simplex Projections, and `ppwDelta3` Lower Bound -/

def besselBaseW3 (y : Space3) : ℝ :=
  1 - abRadSq3 (normSq3 y)

def besselBaseWDkk3 (k : Fin 3) (y : Space3) : ℝ :=
  let t := normSq3 y
  if t < 1 then 2 * besselGp3 t + 4 * (coord3 k y) ^ 2 * besselGpp3 t else 0

lemma contDiff_besselBaseW3 : ContDiff ℝ 1 besselBaseW3 :=
  contDiff_const.sub (contDiff_abRadSq3.comp (contDiff_normSq3.of_le (by simp)))

lemma besselBaseW3_nonneg (y : Space3) : 0 ≤ besselBaseW3 y := by
  unfold besselBaseW3
  linarith [(abRadSq3_bounds (normSq3_nonneg y)).2]

lemma besselBaseW3_eq_zero_of_ge_one {y : Space3} (ht : 1 ≤ normSq3 y) :
    besselBaseW3 y = 0 := by
  unfold besselBaseW3; rw [abRadSq3_eq_one_of_ge_one ht, sub_self]

lemma besselBaseW3_eq_of_lt_one {y : Space3} (ht : normSq3 y < 1) :
    besselBaseW3 y = (1 - normSq3 y) ^ 2 * besselHw0_3 (normSq3 y) := by
  set t := normSq3 y
  have hu : 1 - t ≠ 0 := ne_of_gt (by linarith)
  have hγ : abLimitGamma3 ≠ 0 := ne_of_gt abLimitGamma3_pos
  have hD : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
  unfold besselBaseW3 abRadSq3 abProfile3 besselHw0_3 besselP3
  change 1 - t * (if t < 1 then abNum3 t / (abLimitGamma3 * abDen3 t) else 1 / Real.sqrt t) ^ 2 =
    (1 - t) ^ 2 * ((1 - t * (abNum3 t / (abLimitGamma3 * abDen3 t)) ^ 2) / (1 - t) ^ 2)
  simp only [ht, ↓reduceIte]
  field_simp [hu]

private lemma hasFDerivAt_normSq3_lin (y : Space3) :
    HasFDerivAt normSq3
      ((2 * y.1) • linProj3_1 + (2 * y.2.1) • linProj3_2 + (2 * y.2.2) • linProj3_3) y := by
  unfold normSq3
  have h1 : HasFDerivAt (fun q : Space3 => q.1 ^ 2) ((2 * y.1) • linProj3_1) y :=
    ((linProj3_1.hasFDerivAt (x := y)).pow 2).congr_fderiv
      (ContinuousLinearMap.ext (fun v => by simp [linProj3_1, smul_eq_mul]))
  have h2 : HasFDerivAt (fun q : Space3 => q.2.1 ^ 2) ((2 * y.2.1) • linProj3_2) y :=
    ((linProj3_2.hasFDerivAt (x := y)).pow 2).congr_fderiv
      (ContinuousLinearMap.ext (fun v => by simp [linProj3_2, smul_eq_mul]))
  have h3 : HasFDerivAt (fun q : Space3 => q.2.2 ^ 2) ((2 * y.2.2) • linProj3_3) y :=
    ((linProj3_3.hasFDerivAt (x := y)).pow 2).congr_fderiv
      (ContinuousLinearMap.ext (fun v => by simp [linProj3_3, smul_eq_mul]))
  exact (h1.add h2).add h3

lemma spaceGrad_besselBaseW3_of_ne_one {y : Space3} (hne : normSq3 y ≠ 1) :
    spaceGrad besselBaseW3 y =
      if normSq3 y < 1 then
        (2 * y.1 * besselGp3 (normSq3 y),
         2 * y.2.1 * besselGp3 (normSq3 y),
         2 * y.2.2 * besselGp3 (normSq3 y))
      else (0, 0, 0) := by
  have hnorm_cont : Continuous normSq3 := contDiff_normSq3.continuous
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hev : besselBaseW3 =ᶠ[𝓝 y]
        fun p : Space3 => 1 - normSq3 p * (besselP3 (normSq3 p)) ^ 2 := by
      filter_upwards [hnorm_cont.continuousAt.eventually (Iio_mem_nhds hlt)] with p hp
      unfold besselBaseW3 abRadSq3 abProfile3 besselP3
      simp only [hp, ↓reduceIte]
    have hrad : HasDerivAt (fun s : ℝ => 1 - s * (besselP3 s) ^ 2)
        (besselGp3 (normSq3 y)) (normSq3 y) := by
      have hp := hasDerivAt_besselP3 hlt
      have h1 := ((hasDerivAt_id' _).mul (hp.pow 2)).const_sub (1 : ℝ)
      change HasDerivAt (fun s : ℝ => 1 - s * (besselP3 s) ^ 2) _ _ at h1
      exact h1.congr_deriv (by unfold besselGp3; dsimp only [Pi.pow_apply]; ring)
    have hcomp := HasDerivAt.comp_hasFDerivAt y hrad (hasFDerivAt_normSq3_lin y)
    have hfd : HasFDerivAt besselBaseW3 _ y := hcomp.congr_of_eventuallyEq hev
    unfold spaceGrad
    rw [hfd.fderiv]
    exact Prod.ext (by simp [linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]; ring)
      (Prod.ext (by simp [linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]; ring)
        (by simp [linProj3_1, linProj3_2, linProj3_3, smul_eq_mul]; ring))
  · have hnot : ¬ (normSq3 y < 1) := not_lt.mpr (le_of_lt hgt)
    simp only [hnot, ↓reduceIte]
    have hev : besselBaseW3 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hnorm_cont.continuousAt.eventually (Ioi_mem_nhds hgt)] with p hp
      exact besselBaseW3_eq_zero_of_ge_one (le_of_lt hp)
    have hfd : HasFDerivAt besselBaseW3 (0 : Space3 →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev
    unfold spaceGrad
    rw [hfd.fderiv]
    simp

private lemma hasDerivAt_besselGp3 {t : ℝ} (ht : t < 1) :
    HasDerivAt besselGp3 (besselGpp3 t) t := by
  unfold besselGp3 besselGpp3
  have hp := hasDerivAt_besselP3 ht
  have hpd := hasDerivAt_besselPD1_3 ht
  have h1 := (hp.pow 2).neg
  have h2 := (((hasDerivAt_id' t).const_mul 2).mul hp).mul hpd
  change HasDerivAt (fun s => -(besselP3 s) ^ 2 - 2 * s * besselP3 s * besselPD1_3 s) _ t
  exact (h1.sub h2).congr_deriv (by dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]; ring)

def besselWeightPiece3 (R₁ R₂ R₃ : ℝ) : WeightPiece3 R₁ R₂ R₃ :=
  let P := Classical.choice (exists_clampedBesselPack3 certRegime1)
  { w := besselBaseW3
    w11 := besselBaseWDkk3 ⟨0, by decide⟩
    w22 := besselBaseWDkk3 ⟨1, by decide⟩
    w33 := besselBaseWDkk3 ⟨2, by decide⟩
    contDiff_w := contDiff_besselBaseW3
    w_bdd := by
      have hw_cd := contDiff_besselBaseW3
      obtain ⟨B0, _, hb0⟩ := exists_bound_of_continuous_zero_outside3 zero_le_one hw_cd.continuous
        (fun y hy => besselBaseW3_eq_zero_of_ge_one hy.le)
      obtain ⟨B1, _, hb1⟩ := exists_bound_of_continuous_zero_outside3 zero_le_one
        (continuous_coord3_spaceGrad hw_cd ⟨0, by decide⟩)
        (fun y hy => by
          change (spaceGrad besselBaseW3 y).1 = 0
          rw [spaceGrad_besselBaseW3_of_ne_one (ne_of_gt hy)]
          simp only [not_lt.mpr hy.le, ↓reduceIte])
      obtain ⟨B2, _, hb2⟩ := exists_bound_of_continuous_zero_outside3 zero_le_one
        (continuous_coord3_spaceGrad hw_cd ⟨1, by decide⟩)
        (fun y hy => by
          change (spaceGrad besselBaseW3 y).2.1 = 0
          rw [spaceGrad_besselBaseW3_of_ne_one (ne_of_gt hy)]
          simp only [not_lt.mpr hy.le, ↓reduceIte])
      obtain ⟨B3, _, hb3⟩ := exists_bound_of_continuous_zero_outside3 zero_le_one
        (continuous_coord3_spaceGrad hw_cd ⟨2, by decide⟩)
        (fun y hy => by
          change (spaceGrad besselBaseW3 y).2.2 = 0
          rw [spaceGrad_besselBaseW3_of_ne_one (ne_of_gt hy)]
          simp only [not_lt.mpr hy.le, ↓reduceIte])
      exact ⟨B0 + B1 + B2 + B3, by positivity, fun y =>
        ⟨(hb0 y).trans (by linarith), (hb1 y).trans (by linarith),
         (hb2 y).trans (by linarith), (hb3 y).trans (by linarith)⟩⟩
    meas_w11 := by
      have heq : besselBaseWDkk3 ⟨0, by decide⟩ =
          fun y => if normSq3 y < 1 then
            2 * P.gp_c (normSq3 y) + 4 * y.1 ^ 2 * P.gpp_c (normSq3 y) else 0 := by
        ext y; unfold besselBaseWDkk3 coord3; dsimp only
        by_cases hlt : normSq3 y < 1
        · have he := P.eq_on (normSq3 y) ⟨normSq3_nonneg y, hlt⟩
          simp only [hlt, ↓reduceIte, he.1, he.2.1]
        · simp only [hlt, ↓reduceIte]
      rw [heq]
      exact aestronglyMeasurable_if_normSq3_lt
        ((continuous_const.mul (P.cont_gp.comp contDiff_normSq3.continuous)).add
          ((continuous_const.mul (continuous_fst.pow 2)).mul
            (P.cont_gpp.comp contDiff_normSq3.continuous)))
    meas_w22 := by
      have heq : besselBaseWDkk3 ⟨1, by decide⟩ =
          fun y => if normSq3 y < 1 then
            2 * P.gp_c (normSq3 y) + 4 * y.2.1 ^ 2 * P.gpp_c (normSq3 y) else 0 := by
        ext y; unfold besselBaseWDkk3 coord3; dsimp only
        by_cases hlt : normSq3 y < 1
        · have he := P.eq_on (normSq3 y) ⟨normSq3_nonneg y, hlt⟩
          simp only [hlt, ↓reduceIte, he.1, he.2.1]
        · simp only [hlt, ↓reduceIte]
      rw [heq]
      exact aestronglyMeasurable_if_normSq3_lt
        ((continuous_const.mul (P.cont_gp.comp contDiff_normSq3.continuous)).add
          ((continuous_const.mul ((continuous_fst.comp continuous_snd).pow 2)).mul
            (P.cont_gpp.comp contDiff_normSq3.continuous)))
    meas_w33 := by
      have heq : besselBaseWDkk3 ⟨2, by decide⟩ =
          fun y => if normSq3 y < 1 then
            2 * P.gp_c (normSq3 y) + 4 * y.2.2 ^ 2 * P.gpp_c (normSq3 y) else 0 := by
        ext y; unfold besselBaseWDkk3 coord3; dsimp only
        by_cases hlt : normSq3 y < 1
        · have he := P.eq_on (normSq3 y) ⟨normSq3_nonneg y, hlt⟩
          simp only [hlt, ↓reduceIte, he.1, he.2.1]
        · simp only [hlt, ↓reduceIte]
      rw [heq]
      exact aestronglyMeasurable_if_normSq3_lt
        ((continuous_const.mul (P.cont_gp.comp contDiff_normSq3.continuous)).add
          ((continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2)).mul
            (P.cont_gpp.comp contDiff_normSq3.continuous)))
    w2_bdd := by
      have mk_b (k : Fin 3) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |besselBaseWDkk3 k y| ≤ B := by
        let g : Space3 → ℝ := fun y =>
          2 * P.gp_c (normSq3 y) + 4 * (coord3 k y) ^ 2 * P.gpp_c (normSq3 y)
        have hg_c : Continuous g :=
          (continuous_const.mul (P.cont_gp.comp contDiff_normSq3.continuous)).add
            ((continuous_const.mul ((continuous_coord3_k k).pow 2)).mul
              (P.cont_gpp.comp contDiff_normSq3.continuous))
        exact exists_bound_of_piecewise_ball3 zero_le_one hg_c
          (fun y hlt => by
            have he := P.eq_on (normSq3 y) ⟨normSq3_nonneg y, hlt⟩
            unfold besselBaseWDkk3; simp only [hlt, ↓reduceIte, g, he.1, he.2.1, le_rfl])
          (fun y hge => by unfold besselBaseWDkk3; simp [not_lt.mpr hge])
      obtain ⟨B1, _, hb1⟩ := mk_b ⟨0, by decide⟩
      obtain ⟨B2, _, hb2⟩ := mk_b ⟨1, by decide⟩
      obtain ⟨B3, _, hb3⟩ := mk_b ⟨2, by decide⟩
      exact ⟨B1 + B2 + B3, by positivity, fun y =>
        ⟨(hb1 y).trans (by linarith), (hb2 y).trans (by linarith), (hb3 y).trans (by linarith)⟩⟩
    deriv_w11 := fun y hy => by
      have hne : normSq3 y ≠ 1 := fun h1 => hy (Or.inl h1)
      have hct : Continuous (fun s : ℝ => normSq3 (s, y.2.1, y.2.2)) :=
        contDiff_normSq3.continuous.comp (continuous_id.prodMk continuous_const)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · unfold besselBaseWDkk3 coord3; dsimp only; simp only [hlt, ↓reduceIte]
        have hev : (fun s => (spaceGrad besselBaseW3 (s, y.2.1, y.2.2)).1) =ᶠ[𝓝 y.1]
            fun s => 2 * s * besselGp3 (normSq3 (s, y.2.1, y.2.2)) := by
          filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
          have hs' : normSq3 (s, y.2.1, y.2.2) < 1 := hs
          rw [spaceGrad_besselBaseW3_of_ne_one (ne_of_lt hs')]
          simp only [hs', ↓reduceIte]
        have ht_d : HasDerivAt (fun s : ℝ => normSq3 (s, y.2.1, y.2.2)) (2 * y.1) y.1 := by
          unfold normSq3; simpa using ((hasDerivAt_pow 2 y.1).add_const (y.2.1 ^ 2)).add_const (y.2.2 ^ 2)
        have hmul := ((hasDerivAt_id' y.1).const_mul 2).mul
          (HasDerivAt.comp y.1 (hasDerivAt_besselGp3 hlt) ht_d)
        exact (hmul.congr_deriv (by dsimp only [Function.comp_apply]; ring)).congr_of_eventuallyEq hev
      · unfold besselBaseWDkk3; simp only [not_lt.mpr hgt.le, ↓reduceIte]
        have hev : (fun s => (spaceGrad besselBaseW3 (s, y.2.1, y.2.2)).1) =ᶠ[𝓝 y.1] fun _ => 0 := by
          filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
          have hs' : 1 < normSq3 (s, y.2.1, y.2.2) := hs
          rw [spaceGrad_besselBaseW3_of_ne_one (ne_of_gt hs')]
          simp only [not_lt.mpr hs'.le, ↓reduceIte]
        exact (hasDerivAt_const y.1 0).congr_of_eventuallyEq hev
    deriv_w22 := fun y hy => by
      have hne : normSq3 y ≠ 1 := fun h1 => hy (Or.inl h1)
      have hct : Continuous (fun s : ℝ => normSq3 (y.1, s, y.2.2)) :=
        contDiff_normSq3.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · unfold besselBaseWDkk3 coord3; dsimp only; simp only [hlt, ↓reduceIte]
        have hev : (fun s => (spaceGrad besselBaseW3 (y.1, s, y.2.2)).2.1) =ᶠ[𝓝 y.2.1]
            fun s => 2 * s * besselGp3 (normSq3 (y.1, s, y.2.2)) := by
          filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
          have hs' : normSq3 (y.1, s, y.2.2) < 1 := hs
          rw [spaceGrad_besselBaseW3_of_ne_one (ne_of_lt hs')]
          simp only [hs', ↓reduceIte]
        have ht_d : HasDerivAt (fun s : ℝ => normSq3 (y.1, s, y.2.2)) (2 * y.2.1) y.2.1 := by
          unfold normSq3; simpa using ((hasDerivAt_pow 2 y.2.1).const_add (y.1 ^ 2)).add_const (y.2.2 ^ 2)
        have hmul := ((hasDerivAt_id' y.2.1).const_mul 2).mul
          (HasDerivAt.comp y.2.1 (hasDerivAt_besselGp3 hlt) ht_d)
        exact (hmul.congr_deriv (by dsimp only [Function.comp_apply]; ring)).congr_of_eventuallyEq hev
      · unfold besselBaseWDkk3; simp only [not_lt.mpr hgt.le, ↓reduceIte]
        have hev : (fun s => (spaceGrad besselBaseW3 (y.1, s, y.2.2)).2.1) =ᶠ[𝓝 y.2.1] fun _ => 0 := by
          filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
          have hs' : 1 < normSq3 (y.1, s, y.2.2) := hs
          rw [spaceGrad_besselBaseW3_of_ne_one (ne_of_gt hs')]
          simp only [not_lt.mpr hs'.le, ↓reduceIte]
        exact (hasDerivAt_const y.2.1 0).congr_of_eventuallyEq hev
    deriv_w33 := fun y hy => by
      have hne : normSq3 y ≠ 1 := fun h1 => hy (Or.inl h1)
      have hct : Continuous (fun s : ℝ => normSq3 (y.1, y.2.1, s)) :=
        contDiff_normSq3.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · unfold besselBaseWDkk3 coord3; dsimp only; simp only [hlt, ↓reduceIte]
        have hev : (fun s => (spaceGrad besselBaseW3 (y.1, y.2.1, s)).2.2) =ᶠ[𝓝 y.2.2]
            fun s => 2 * s * besselGp3 (normSq3 (y.1, y.2.1, s)) := by
          filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
          have hs' : normSq3 (y.1, y.2.1, s) < 1 := hs
          rw [spaceGrad_besselBaseW3_of_ne_one (ne_of_lt hs')]
          simp only [hs', ↓reduceIte]
        have ht_d : HasDerivAt (fun s : ℝ => normSq3 (y.1, y.2.1, s)) (2 * y.2.2) y.2.2 := by
          unfold normSq3; simpa using (hasDerivAt_pow 2 y.2.2).const_add (y.1 ^ 2 + y.2.1 ^ 2)
        have hmul := ((hasDerivAt_id' y.2.2).const_mul 2).mul
          (HasDerivAt.comp y.2.2 (hasDerivAt_besselGp3 hlt) ht_d)
        exact (hmul.congr_deriv (by dsimp only [Function.comp_apply]; ring)).congr_of_eventuallyEq hev
      · unfold besselBaseWDkk3; simp only [not_lt.mpr hgt.le, ↓reduceIte]
        have hev : (fun s => (spaceGrad besselBaseW3 (y.1, y.2.1, s)).2.2) =ᶠ[𝓝 y.2.2] fun _ => 0 := by
          filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
          have hs' : 1 < normSq3 (y.1, y.2.1, s) := hs
          rw [spaceGrad_besselBaseW3_of_ne_one (ne_of_gt hs')]
          simp only [not_lt.mpr hs'.le, ↓reduceIte]
        exact (hasDerivAt_const y.2.2 0).congr_of_eventuallyEq hev }

/-- General unit-ball drift piece `if normSq3 y < 1 then coord3 k y * (1 - normSq3 y) * K y else 0`
across `bartaSurfaceSet3 R₁ R₂ R₃`. -/
def mkBallDriftPiece3 (k : Fin 3) (R₁ R₂ R₃ : ℝ)
    {K K_c dG dG_c : Space3 → ℝ}
    (hKc : Continuous K_c) (hdGc : Continuous dG_c)
    (hK_eq : ∀ y : Space3, normSq3 y < 1 → K_c y = K y)
    (hdG_eq : ∀ y : Space3, normSq3 y < 1 → dG_c y = dG y)
    (hderiv : ∀ y : Space3, normSq3 y < 1 →
      match k.val with
      | 0 => HasDerivAt (fun s => s * (1 - normSq3 (s, y.2.1, y.2.2)) * K (s, y.2.1, y.2.2)) (dG y) y.1
      | 1 => HasDerivAt (fun s => s * (1 - normSq3 (y.1, s, y.2.2)) * K (y.1, s, y.2.2)) (dG y) y.2.1
      | _ => HasDerivAt (fun s => s * (1 - normSq3 (y.1, y.2.1, s)) * K (y.1, y.2.1, s)) (dG y) y.2.2) :
    DriftPiece3 k R₁ R₂ R₃ where
  U y := if normSq3 y < 1 then coord3 k y * (1 - normSq3 y) * K y else 0
  dU y := if normSq3 y < 1 then dG y else 0
  cont_U := by
    let g : Space3 → ℝ := fun y => coord3 k y * (1 - normSq3 y) * K_c y
    have hg : Continuous g :=
      ((continuous_coord3_k k).mul (continuous_const.sub contDiff_normSq3.continuous)).mul hKc
    have heq : (fun y : Space3 => if normSq3 y < 1 then coord3 k y * (1 - normSq3 y) * K y else 0) =
        fun y => if normSq3 y < 1 then g y else 0 := by
      ext y; by_cases hlt : normSq3 y < 1 <;> simp [hlt, g, hK_eq]
    rw [heq]
    exact continuous_if_normSq3_lt_one hg (fun y hy => by dsimp [g]; rw [hy]; ring)
  U_bdd := by
    let g : Space3 → ℝ := fun y => coord3 k y * (1 - normSq3 y) * K_c y
    have hg : Continuous g :=
      ((continuous_coord3_k k).mul (continuous_const.sub contDiff_normSq3.continuous)).mul hKc
    exact exists_bound_of_piecewise_ball3 zero_le_one hg
      (fun y hy => by simp [hy, g, hK_eq y hy])
      (fun y hy => by simp [not_lt.mpr hy])
  meas_dU := by
    have heq : (fun y : Space3 => if normSq3 y < 1 then dG y else 0) =
        fun y => if normSq3 y < 1 then dG_c y else 0 := by
      ext y; by_cases hlt : normSq3 y < 1 <;> simp [hlt, hdG_eq]
    rw [heq]
    exact aestronglyMeasurable_if_normSq3_lt hdGc
  dU_bdd := exists_bound_of_piecewise_ball3 zero_le_one hdGc
    (fun y hy => by simp [hy, hdG_eq y hy])
    (fun y hy => by simp [not_lt.mpr hy])
  deriv_U y hy := by
    have hne : normSq3 y ≠ 1 := fun h1 => hy (Or.inl h1)
    fin_cases k
    · dsimp only
      have hct : Continuous (fun s : ℝ => normSq3 (s, y.2.1, y.2.2)) :=
        contDiff_normSq3.continuous.comp (continuous_id.prodMk continuous_const)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        have hev : (fun s => if normSq3 (s, y.2.1, y.2.2) < 1 then
            coord3 ⟨0, by decide⟩ (s, y.2.1, y.2.2) * (1 - normSq3 (s, y.2.1, y.2.2)) *
              K (s, y.2.1, y.2.2) else 0) =ᶠ[𝓝 y.1]
            fun s => s * (1 - normSq3 (s, y.2.1, y.2.2)) * K (s, y.2.1, y.2.2) := by
          filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
          have hs' : normSq3 (s, y.2.1, y.2.2) < 1 := hs
          simp [hs', coord3]
        exact (hderiv y hlt).congr_of_eventuallyEq hev
      · simp only [not_lt.mpr hgt.le, ↓reduceIte]
        have hev : (fun s => if normSq3 (s, y.2.1, y.2.2) < 1 then
            coord3 ⟨0, by decide⟩ (s, y.2.1, y.2.2) * (1 - normSq3 (s, y.2.1, y.2.2)) *
              K (s, y.2.1, y.2.2) else 0) =ᶠ[𝓝 y.1] fun _ => 0 := by
          filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
          have hs' : 1 < normSq3 (s, y.2.1, y.2.2) := hs
          simp [not_lt.mpr hs'.le]
        exact (hasDerivAt_const y.1 0).congr_of_eventuallyEq hev
    · dsimp only
      have hct : Continuous (fun s : ℝ => normSq3 (y.1, s, y.2.2)) :=
        contDiff_normSq3.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        have hev : (fun s => if normSq3 (y.1, s, y.2.2) < 1 then
            coord3 ⟨1, by decide⟩ (y.1, s, y.2.2) * (1 - normSq3 (y.1, s, y.2.2)) *
              K (y.1, s, y.2.2) else 0) =ᶠ[𝓝 y.2.1]
            fun s => s * (1 - normSq3 (y.1, s, y.2.2)) * K (y.1, s, y.2.2) := by
          filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
          have hs' : normSq3 (y.1, s, y.2.2) < 1 := hs
          simp [hs', coord3]
        exact (hderiv y hlt).congr_of_eventuallyEq hev
      · simp only [not_lt.mpr hgt.le, ↓reduceIte]
        have hev : (fun s => if normSq3 (y.1, s, y.2.2) < 1 then
            coord3 ⟨1, by decide⟩ (y.1, s, y.2.2) * (1 - normSq3 (y.1, s, y.2.2)) *
              K (y.1, s, y.2.2) else 0) =ᶠ[𝓝 y.2.1] fun _ => 0 := by
          filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
          have hs' : 1 < normSq3 (y.1, s, y.2.2) := hs
          simp [not_lt.mpr hs'.le]
        exact (hasDerivAt_const y.2.1 0).congr_of_eventuallyEq hev
    · dsimp only
      have hct : Continuous (fun s : ℝ => normSq3 (y.1, y.2.1, s)) :=
        contDiff_normSq3.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        have hev : (fun s => if normSq3 (y.1, y.2.1, s) < 1 then
            coord3 ⟨2, by decide⟩ (y.1, y.2.1, s) * (1 - normSq3 (y.1, y.2.1, s)) *
              K (y.1, y.2.1, s) else 0) =ᶠ[𝓝 y.2.2]
            fun s => s * (1 - normSq3 (y.1, y.2.1, s)) * K (y.1, y.2.1, s) := by
          filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
          have hs' : normSq3 (y.1, y.2.1, s) < 1 := hs
          simp [hs', coord3]
        exact (hderiv y hlt).congr_of_eventuallyEq hev
      · simp only [not_lt.mpr hgt.le, ↓reduceIte]
        have hev : (fun s => if normSq3 (y.1, y.2.1, s) < 1 then
            coord3 ⟨2, by decide⟩ (y.1, y.2.1, s) * (1 - normSq3 (y.1, y.2.1, s)) *
              K (y.1, y.2.1, s) else 0) =ᶠ[𝓝 y.2.2] fun _ => 0 := by
          filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
          have hs' : 1 < normSq3 (y.1, y.2.1, s) := hs
          simp [not_lt.mpr hs'.le]
        exact (hasDerivAt_const y.2.2 0).congr_of_eventuallyEq hev

/-- Base isotropic spherical-Bessel drift piece along axis `k`:
`U_k(y) = 2 y_k u_{0,rad}(|y|²) = 2 y_k (1 - |y|²) K₀(|y|²)` on `|y|² < 1` (`0` on `|y|² ≥ 1`),
`dU_k(y) = 2 u_{0,rad}(|y|²) + 4 y_k² u'_{0,rad}(|y|²)` on `|y|² < 1` (`0` on `|y|² ≥ 1`). -/
def besselDriftPiece3 (k : Fin 3) (R₁ R₂ R₃ : ℝ) : DriftPiece3 k R₁ R₂ R₃ :=
  let P := Classical.choice (exists_clampedBesselPack3 certRegime1)
  mkBallDriftPiece3 k R₁ R₂ R₃
    (K := fun y => 2 * besselK0_3 (normSq3 y))
    (K_c := fun y => 2 * P.K0_c (normSq3 y))
    (dG := fun y => 2 * besselU0_3 (normSq3 y) + 4 * (coord3 k y) ^ 2 * besselU0D1_3 (normSq3 y))
    (dG_c := fun y =>
      2 * (1 - normSq3 y) * P.K0_c (normSq3 y) + 4 * (coord3 k y) ^ 2 * P.U0D1_c (normSq3 y))
    (continuous_const.mul (P.cont_K0.comp contDiff_normSq3.continuous))
    ((((continuous_const.mul (continuous_const.sub contDiff_normSq3.continuous)).mul
      (P.cont_K0.comp contDiff_normSq3.continuous))).add
      (((continuous_const.mul ((continuous_coord3_k k).pow 2))).mul
        (P.cont_U0D1.comp contDiff_normSq3.continuous)))
    (fun y hlt => by rw [(P.eq_on (normSq3 y) ⟨normSq3_nonneg y, hlt⟩).2.2.2.2.2.1])
    (fun y hlt => by
      have he := P.eq_on (normSq3 y) ⟨normSq3_nonneg y, hlt⟩
      rw [he.2.2.2.2.2.1, he.2.2.2.2.2.2.1]; unfold besselU0_3; ring)
    (fun y hlt => by
      rcases y with ⟨y1, y2, y3⟩
      fin_cases k
      · dsimp only [coord3]
        have heq : (fun s => s * (1 - normSq3 (s, y2, y3)) * (2 * besselK0_3 (normSq3 (s, y2, y3)))) =
            fun s => (2 * s) * besselU0_3 (normSq3 (s, y2, y3)) := by
          ext s; unfold besselU0_3; ring
        rw [heq]
        have ht_d : HasDerivAt (fun s : ℝ => normSq3 (s, y2, y3)) (2 * y1) y1 := by
          unfold normSq3; simpa using ((hasDerivAt_pow 2 y1).add_const (y2 ^ 2)).add_const (y3 ^ 2)
        exact ((((hasDerivAt_id' y1).const_mul 2).mul
          (HasDerivAt.comp y1 (hasDerivAt_besselU0_3 hlt) ht_d)).congr_deriv
          (by
            dsimp [Function.comp_apply, coord3]
            ring_nf
            linarith [mul_comm (y1 ^ 2) (besselU0D1_3 (normSq3 (y1, y2, y3)))]))
      · dsimp only [coord3]
        have heq : (fun s => s * (1 - normSq3 (y1, s, y3)) * (2 * besselK0_3 (normSq3 (y1, s, y3)))) =
            fun s => (2 * s) * besselU0_3 (normSq3 (y1, s, y3)) := by
          ext s; unfold besselU0_3; ring
        rw [heq]
        have ht_d : HasDerivAt (fun s : ℝ => normSq3 (y1, s, y3)) (2 * y2) y2 := by
          unfold normSq3; simpa using ((hasDerivAt_pow 2 y2).const_add (y1 ^ 2)).add_const (y3 ^ 2)
        exact ((((hasDerivAt_id' y2).const_mul 2).mul
          (HasDerivAt.comp y2 (hasDerivAt_besselU0_3 hlt) ht_d)).congr_deriv
          (by
            dsimp [Function.comp_apply, coord3]
            ring_nf
            linarith [mul_comm (y2 ^ 2) (besselU0D1_3 (normSq3 (y1, y2, y3)))]))
      · dsimp only [coord3]
        have heq : (fun s => s * (1 - normSq3 (y1, y2, s)) * (2 * besselK0_3 (normSq3 (y1, y2, s)))) =
            fun s => (2 * s) * besselU0_3 (normSq3 (y1, y2, s)) := by
          ext s; unfold besselU0_3; ring
        rw [heq]
        have ht_d : HasDerivAt (fun s : ℝ => normSq3 (y1, y2, s)) (2 * y3) y3 := by
          unfold normSq3; simpa using (hasDerivAt_pow 2 y3).const_add (y1 ^ 2 + y2 ^ 2)
        exact ((((hasDerivAt_id' y3).const_mul 2).mul
          (HasDerivAt.comp y3 (hasDerivAt_besselU0_3 hlt) ht_d)).congr_deriv
          (by
            dsimp [Function.comp_apply, coord3]
            ring_nf
            linarith [mul_comm (y3 ^ 2) (besselU0D1_3 (normSq3 (y1, y2, y3)))])))

/-- Radial simplex projection `u(y) ∈ Δ₂` such that `(|y|² u₁, |y|² u₂, |y|² u₃) = (y₁², y₂², y₃²)`
for every `y ∈ ℝ³` (including `y = 0`). -/
def rayU3 (y : Space3) : Space3 :=
  if normSq3 y = 0 then (1, 0, 0)
  else (y.1 ^ 2 / normSq3 y, y.2.1 ^ 2 / normSq3 y, y.2.2 ^ 2 / normSq3 y)

lemma isSimplex3_rayU3 (y : Space3) : IsSimplex3 (rayU3 y) := by
  unfold rayU3 IsSimplex3
  by_cases h0 : normSq3 y = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < normSq3 y := lt_of_le_of_ne (normSq3_nonneg y) (Ne.symm h0)
    refine ⟨div_nonneg (sq_nonneg _) hpos.le,
            div_nonneg (sq_nonneg _) hpos.le,
            div_nonneg (sq_nonneg _) hpos.le, ?_⟩
    have hsum : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = normSq3 y := rfl
    field_simp [h0]; exact hsum

lemma normSq3_mul_rayU3 (y : Space3) :
    (normSq3 y * (rayU3 y).1, normSq3 y * (rayU3 y).2.1, normSq3 y * (rayU3 y).2.2) =
      (y.1 ^ 2, y.2.1 ^ 2, y.2.2 ^ 2) := by
  unfold rayU3
  by_cases h0 : normSq3 y = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    unfold normSq3 at h0
    have h1 : y.1 ^ 2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2.1, sq_nonneg y.2.2]
    have h2 : y.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2.1, sq_nonneg y.2.2]
    have h3 : y.2.2 ^ 2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2.1, sq_nonneg y.2.2]
    rw [h1, h2, h3]
  · simp only [h0, ↓reduceIte]
    exact Prod.ext (mul_div_cancel₀ _ h0)
      (Prod.ext (mul_div_cancel₀ _ h0) (mul_div_cancel₀ _ h0))

/-- Ellipsoidal simplex projection `eh(y) ∈ Δ₂` for `E(y) > 0`. -/
def ellSum3 (R₁ R₂ R₃ : ℝ) (y : Space3) : ℝ :=
  (ellCoord3 R₁ R₂ R₃ y).1 + (ellCoord3 R₁ R₂ R₃ y).2.1 + (ellCoord3 R₁ R₂ R₃ y).2.2

def ellU3 (R₁ R₂ R₃ : ℝ) (y : Space3) : Space3 :=
  let s := ellSum3 R₁ R₂ R₃ y
  let e := ellCoord3 R₁ R₂ R₃ y
  if s = 0 then (1, 0, 0) else (e.1 / s, e.2.1 / s, e.2.2 / s)

lemma isSimplex3_ellU3 (R₁ R₂ R₃ : ℝ) (y : Space3) : IsSimplex3 (ellU3 R₁ R₂ R₃ y) := by
  unfold ellU3 IsSimplex3
  set s := ellSum3 R₁ R₂ R₃ y
  set e := ellCoord3 R₁ R₂ R₃ y
  by_cases h0 : s = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have he_nn : 0 ≤ e.1 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2 := by
      unfold e ellCoord3; exact ⟨by positivity, by positivity, by positivity⟩
    have hs_nn : 0 ≤ s := by unfold s ellSum3; linarith [he_nn.1, he_nn.2.1, he_nn.2.2]
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm h0)
    refine ⟨div_nonneg he_nn.1 hs_pos.le,
            div_nonneg he_nn.2.1 hs_pos.le,
            div_nonneg he_nn.2.2 hs_pos.le, ?_⟩
    have hsum : e.1 + e.2.1 + e.2.2 = s := rfl
    field_simp [h0]; exact hsum

lemma ellSum3_mul_ellU3 {R₁ R₂ R₃ : ℝ} {y : Space3} (hs : 0 < ellSum3 R₁ R₂ R₃ y) :
    let s := ellSum3 R₁ R₂ R₃ y
    let eh := ellU3 R₁ R₂ R₃ y
    (s * eh.1, s * eh.2.1, s * eh.2.2) = ellCoord3 R₁ R₂ R₃ y := by
  dsimp only
  have h0 : ellSum3 R₁ R₂ R₃ y ≠ 0 := ne_of_gt hs
  unfold ellU3
  simp only [h0, ↓reduceIte]
  exact Prod.ext (mul_div_cancel₀ _ h0)
    (Prod.ext (mul_div_cancel₀ _ h0) (mul_div_cancel₀ _ h0))

/-- Kernel-proved rational lower bound `1032 / 100 < ppwDelta3` (`= j_{3/2, 1}² - π²`). -/
lemma ppwDelta3_gt_1032 : (1032 : ℝ) / 100 < ppwDelta3 := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_gt_31415_div_10000_and_lt_31416_div_10000
  obtain ⟨_, _, _, hj3_lo, _, _⟩ := firstZeroBesselJ3Over2_mem_and_bounds
  unfold ppwDelta3
  have hj_sq : (44934 / 10000 : ℝ) ^ 2 < firstZeroBesselJ3Over2 ^ 2 :=
    pow_lt_pow_left₀ hj3_lo (by norm_num) (by decide : 2 ≠ 0)
  have hpi_sq : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi (by linarith) (by decide : 2 ≠ 0)
  linarith

end

end TruthMines.PPWEigenvalueSumConjecture3D
