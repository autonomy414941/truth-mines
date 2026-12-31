/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.AffineAverage
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Finite Taylor polynomials and their actual derivative jets

The degree condition is expressed through vanishing genuine higher
Fréchet derivatives. In particular the finite Taylor polynomial of an
analytic function has the promised derivative jets at its center.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff BigOperators NNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth function with vanishing derivatives above the given degree. -/
structure JetDegreeLE (d : ℕ) (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  zero_of_lt : ∀ n : ℕ, d < n → ∀ x : E, iteratedFDeriv ℝ n f x = 0

namespace JetDegreeLE

variable {d e : ℕ} {f g : E → F}

theorem mono (h : JetDegreeLE d f) (hde : d ≤ e) : JetDegreeLE e f :=
  ⟨h.smooth, fun n hn => h.zero_of_lt n (hde.trans_lt hn)⟩

theorem const (c : F) : JetDegreeLE 0 (fun _ : E => c) := by
  refine ⟨contDiff_const, ?_⟩
  intro n hn x
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [iteratedFDeriv_succ_const]

theorem add (hf : JetDegreeLE d f) (hg : JetDegreeLE d g) :
    JetDegreeLE d (fun x => f x+g x) := by
  refine ⟨hf.smooth.add hg.smooth, ?_⟩
  intro n hn x
  rw [show iteratedFDeriv ℝ n (fun x => f x+g x) x =
      iteratedFDeriv ℝ n f x + iteratedFDeriv ℝ n g x from
      congrFun (iteratedFDeriv_add (hf.smooth.of_le (by simp)) (hg.smooth.of_le (by simp))) x,
    hf.zero_of_lt n hn, hg.zero_of_lt n hn, add_zero]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (h : ∀ i ∈ s, JetDegreeLE d (f i)) : JetDegreeLE d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (JetDegreeLE.const (E := E) (0:F)).mono (Nat.zero_le d)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G}
    (hf : JetDegreeLE d f) (A : E →L[ℝ] F) (b : F) :
    JetDegreeLE d (fun x => f (A x+b)) := by
  refine ⟨hf.smooth.comp (A.contDiff.add contDiff_const), ?_⟩
  intro n hn x
  rw [iteratedFDeriv_affine (hf.smooth.of_le (by simp)) (m := n) le_rfl, hf.zero_of_lt n hn]
  ext v
  rfl

theorem smul (hf : JetDegreeLE d f) (c : ℝ) : JetDegreeLE d (fun x => c • f x) := by
  refine ⟨hf.smooth.const_smul c, ?_⟩
  intro n hn x
  rw [iteratedFDeriv_const_smul_apply' ((hf.smooth.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt),
    hf.zero_of_lt n hn, smul_zero]

theorem mul {f g : E → ℝ} (hf : JetDegreeLE d f) (hg : JetDegreeLE e g) :
    JetDegreeLE (d+e) (fun x => f x*g x) := by
  refine ⟨hf.smooth.mul hg.smooth, ?_⟩
  intro n hn x
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (by simp)).trans_eq ?_
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hid : d < i
  · rw [hf.zero_of_lt i hid, norm_zero, mul_zero, zero_mul]
  · have hei : e < n-i := by omega
    rw [hg.zero_of_lt (n-i) hei, norm_zero, mul_zero]

theorem pow {f : E → ℝ} (h : JetDegreeLE d f) (k : ℕ) :
    JetDegreeLE (d*k) (fun x => f x^k) := by
  induction k with
  | zero => simpa using JetDegreeLE.const (E := E) (1:ℝ)
  | succ k ih =>
    simpa only [Nat.mul_succ, pow_succ] using ih.mul h

/-- The evaluation of a multilinear map on a linear diagonal has at most
its arity as degree. -/
theorem multilinear_comp {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (M : ContinuousMultilinearMap ℝ H F) (A : E →L[ℝ] (∀ i, H i)) :
    JetDegreeLE (Fintype.card ι) (fun x => M (A x)) := by
  refine ⟨M.contDiff.comp A.contDiff, ?_⟩
  intro n hn x
  have hM : iteratedFDeriv ℝ n M (A x) = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have h := M.norm_iteratedFDeriv_le n (A x)
    rw [Nat.descFactorial_of_lt hn, Nat.cast_zero, zero_mul, zero_mul] at h
    exact h
  have hh := A.iteratedFDeriv_comp_right (M.contDiff : ContDiff ℝ ∞ M) x
    (show (n : ℕ∞ω) ≤ ∞ by simp)
  change iteratedFDeriv ℝ n (fun x => M (A x)) x = 0
  rw [show (fun x => M (A x)) = (M ∘ A) from rfl, hh, hM]
  ext v
  rfl

theorem diagonal {n : ℕ} (M : E [×n]→L[ℝ] F) :
    JetDegreeLE n (fun x => M (fun _ => x)) := by
  have h := multilinear_comp M (ContinuousLinearMap.pi (fun _ : Fin n => ContinuousLinearMap.id ℝ E))
  rw [Fintype.card_fin] at h
  convert h using 1
  funext x
  rfl

theorem linear (L : E →L[ℝ] F) : JetDegreeLE 1 (L : E → F) := by
  refine ⟨L.contDiff, ?_⟩
  intro n hn x
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : k ≠ 0 := by omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [iteratedFDeriv_succ_eq_comp_right, show (fun y => fderiv ℝ L y) = fun _ => L from funext fun _ => L.fderiv, iteratedFDeriv_succ_const]
  ext v
  simp

end JetDegreeLE

/-- A single homogeneous Taylor term, at the origin. -/
def taylorHomogeneous {n : ℕ} (M : E [×n]→L[ℝ] F) (z : E) : F :=
  ((n.factorial:ℝ)⁻¹) • M (fun _ => z)

theorem taylorHomogeneous_degree {n : ℕ} (M : E [×n]→L[ℝ] F) :
    JetDegreeLE n (taylorHomogeneous M) :=
  (JetDegreeLE.diagonal M).smul _

/-- At the origin a homogeneous Taylor term has no lower derivatives. -/
theorem taylorHomogeneous_derivative_zero_of_lt {n j : ℕ} (M : E [×n]→L[ℝ] F) (h : j < n) :
    iteratedFDeriv ℝ j (taylorHomogeneous M) 0 = 0 := by
  let A : E →L[ℝ] (Fin n → E) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)
  have hA : A 0 = 0 := map_zero _
  have hM : iteratedFDeriv ℝ j M (A 0) = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have hn := M.norm_iteratedFDeriv_le j (A 0)
    rw [hA, norm_zero, Fintype.card_fin, zero_pow (by omega : n-j ≠ 0), mul_zero] at hn
    exact hn
  have he : (fun x => M (fun _ => x)) = M ∘ A := rfl
  have hh := A.iteratedFDeriv_comp_right (M.contDiff : ContDiff ℝ ∞ M) 0
    (show (j : ℕ∞ω) ≤ ∞ by simp)
  unfold taylorHomogeneous
  rw [iteratedFDeriv_const_smul_apply' (((JetDegreeLE.diagonal M).smooth.of_le
    (show (j : ℕ∞ω) ≤ ∞ by simp)).contDiffAt), he, hh, hM]
  ext v
  simp

/-- The top derivative of the homogeneous term is its symmetric
multilinear coefficient, when that coefficient is symmetric. -/
theorem taylorHomogeneous_derivative_top {n : ℕ} (M : E [×n]→L[ℝ] F)
    (hs : ∀ v : Fin n → E, ∀ σ : Equiv.Perm (Fin n), M (v ∘ σ) = M v) (x : E) :
    iteratedFDeriv ℝ n (taylorHomogeneous M) x = M := by
  unfold taylorHomogeneous
  rw [iteratedFDeriv_const_smul_apply' (((JetDegreeLE.diagonal M).smooth.of_le
    (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt)]
  ext v
  rw [smul_apply, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  simp only [show (fun σ : Equiv.Perm (Fin n) => M (fun i => v (σ i))) = fun _ => M v from
    funext (fun σ => hs v σ), Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The ordinary Taylor polynomial around a point, through total degree d. -/
def jetTaylor (f : E → F) (a : E) (d : ℕ) (z : E) : F :=
  ∑ n ∈ Finset.range (d+1), taylorHomogeneous (iteratedFDeriv ℝ n f a) (z-a)

theorem jetTaylor_degree (f : E → F) (a : E) (d : ℕ) : JetDegreeLE d (jetTaylor f a d) := by
  apply JetDegreeLE.sum
  intro n hn
  have hdeg := (taylorHomogeneous_degree (iteratedFDeriv ℝ n f a)).affine
    (ContinuousLinearMap.id ℝ E) (-a)
  simpa only [ContinuousLinearMap.id_apply, ← sub_eq_add_neg] using
    hdeg.mono (by simpa using hn)

/-- All actual derivatives through degree d of the Taylor polynomial agree
with those of the analytic function at its center. -/
theorem iteratedFDeriv_jetTaylor_center {f : E → F} {a : E} (hf : ContDiffAt ℝ ω f a)
    {d j : ℕ} (hj : j ≤ d) : iteratedFDeriv ℝ j (jetTaylor f a d) a = iteratedFDeriv ℝ j f a := by
  unfold jetTaylor
  rw [iteratedFDeriv_fun_sum_apply]
  · rw [Finset.sum_eq_single j]
    · have ht := taylorHomogeneous_derivative_top (iteratedFDeriv ℝ j f a)
        (fun v σ => hf.iteratedFDeriv_comp_perm v σ) 0
      rw [iteratedFDeriv_comp_sub, sub_self]
      exact ht
    · intro n hn hnj
      rw [iteratedFDeriv_comp_sub, sub_self]
      rcases lt_or_gt_of_ne hnj with h | h
      · exact (taylorHomogeneous_degree _).zero_of_lt j h 0
      · exact taylorHomogeneous_derivative_zero_of_lt _ h
    · exact fun h => False.elim (h (Finset.mem_range.mpr (by omega)))
  · intro n hn
    exact ((taylorHomogeneous_degree (iteratedFDeriv ℝ n f a)).smooth.comp
      (contDiff_id.sub contDiff_const)).of_le (show (j : ℕ∞ω) ≤ ∞ by simp) |>.contDiffAt

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
