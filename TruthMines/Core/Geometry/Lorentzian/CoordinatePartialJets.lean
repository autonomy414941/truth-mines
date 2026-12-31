/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Word-indexed coordinate jets

The smooth iterated partial derivatives used by the four- and five-dimensional
horizon calculations are the same word-indexed evaluation of Mathlib's
iterated Fréchet derivative. The word presentation records each occurrence
of a distinguished transverse direction, which is needed for normal-order
flatness. The existing coordinate basis family is retained, without any
change of norm or derivative.
-/

@[expose] public noncomputable section

open Filter Set Finset
open scoped ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.Coordinate

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (e : ι → E)

/-- Iteration of the actual coordinate partial derivative along a finite word. -/
def iterPartialAlong (L : List ι) (f : E → ℝ) : E → ℝ :=
  L.foldr (partialAlong e) f

@[simp] theorem iterPartialAlong_nil (f : E → ℝ) :
    iterPartialAlong e [] f = f := rfl

@[simp] theorem iterPartialAlong_cons (i : ι) (L : List ι) (f : E → ℝ) :
    iterPartialAlong e (i :: L) f = partialAlong e i (iterPartialAlong e L f) := rfl

theorem iterPartialAlong_append (L M : List ι) (f : E → ℝ) :
    iterPartialAlong e (L ++ M) f = iterPartialAlong e L (iterPartialAlong e M f) := by
  simp [iterPartialAlong, List.foldr_append]

theorem contDiffOn_partialAlong {V : Set E} (hV : IsOpen V)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) (i : ι) :
    ContDiffOn ℝ ∞ (partialAlong e i f) V :=
  ((hf.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const)

theorem contDiffOn_iterPartialAlong {V : Set E} (hV : IsOpen V)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) :
    ∀ L : List ι, ContDiffOn ℝ ∞ (iterPartialAlong e L f) V
  | [] => hf
  | i :: L => contDiffOn_partialAlong e hV (contDiffOn_iterPartialAlong hV hf L) i

theorem iterPartialAlong_congr_nhds (L : List ι) {f g : E → ℝ} {z : E}
    (hev : f =ᶠ[𝓝 z] g) :
    iterPartialAlong e L f z = iterPartialAlong e L g z := by
  induction L generalizing z with
  | nil => exact hev.self_of_nhds
  | cons i L ih =>
    refine partialAlong_congr_nhds e ?_ i
    rcases _root_.eventually_nhds_iff.mp hev with ⟨U, hU_eq, hU_open, hzU⟩
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    exact ih (_root_.eventually_nhds_iff.mpr ⟨U, hU_eq, hU_open, hw⟩)

/-- The word-indexed jet is the evaluation of the native iterated Fréchet
derivative on the corresponding tuple of fixed directions. -/
theorem iterPartialAlong_eq_iteratedFDeriv {V : Set E} (hV : IsOpen V)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) (L : List ι) {z : E} (hz : z ∈ V) :
    iterPartialAlong e L f z = iteratedFDeriv ℝ L.length f z (fun i => e (L.get i)) := by
  induction L generalizing z with
  | nil => simp [iteratedFDeriv_zero_apply]
  | cons i L ih =>
    have hev : iterPartialAlong e L f =ᶠ[𝓝 z]
        fun w => iteratedFDeriv ℝ L.length f w (fun j => e (L.get j)) := by
      filter_upwards [hV.mem_nhds hz] with w hw using ih hw
    rw [iterPartialAlong_cons, partialAlong_congr_nhds e hev]
    have hs : ContDiffAt ℝ (L.length + 1 : ℕ) f z :=
      (hf.contDiffAt (hV.mem_nhds hz)).of_le (by simp)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ L.length f) z :=
      hs.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self L.length)
    change _ = iteratedFDeriv ℝ (L.length + 1) f z _
    rw [hd.iteratedFDeriv_succ_apply_left']
    rfl

theorem iterPartialAlong_perm {V : Set E} (hV : IsOpen V)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    {L M : List ι} (hperm : L.Perm M) :
    ∀ {z : E}, z ∈ V → iterPartialAlong e L f z = iterPartialAlong e M f z := by
  induction hperm with
  | nil => intro _ _; rfl
  | @cons i L M _ ih =>
    intro z hz
    refine partialAlong_congr_nhds e ?_ i
    filter_upwards [hV.mem_nhds hz] with w hw using ih hw
  | swap i j L =>
    intro z hz
    exact partial_comm e hV (contDiffOn_iterPartialAlong e hV hf L) hz j i
  | trans _ _ ih₁ ih₂ =>
    intro z hz
    exact (ih₁ hz).trans (ih₂ hz)

theorem iterPartialAlong_const (L : List ι) (c : ℝ) (z : E) :
    iterPartialAlong e L (fun _ => c) z = if L = [] then c else 0 := by
  induction L generalizing z with
  | nil => simp
  | cons i L ih =>
    cases L with
    | nil => simp [partialAlong_const]
    | cons j M =>
      have he : iterPartialAlong e (j :: M) (fun _ => c) = fun _ => (0 : ℝ) := by
        funext w
        simpa using ih w
      simp [he, partialAlong_const]

theorem iterPartialAlong_add {V : Set E} (hV : IsOpen V)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    (L : List ι) {z : E} (hz : z ∈ V) :
    iterPartialAlong e L (fun w => f w + g w) z =
      iterPartialAlong e L f z + iterPartialAlong e L g z := by
  rw [iterPartialAlong_eq_iteratedFDeriv e hV (hf.add hg) L hz,
    iterPartialAlong_eq_iteratedFDeriv e hV hf L hz,
    iterPartialAlong_eq_iteratedFDeriv e hV hg L hz]
  change iteratedFDeriv ℝ L.length (f + g) z _ = _
  rw [iteratedFDeriv_add_apply
    ((hf.contDiffAt (hV.mem_nhds hz)).of_le (by simp))
    ((hg.contDiffAt (hV.mem_nhds hz)).of_le (by simp))]
  rfl

theorem iterPartialAlong_const_mul {V : Set E} (hV : IsOpen V) (c : ℝ)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) (L : List ι) {z : E} (hz : z ∈ V) :
    iterPartialAlong e L (fun w => c * f w) z = c * iterPartialAlong e L f z := by
  rw [iterPartialAlong_eq_iteratedFDeriv e hV (contDiffOn_const.mul hf) L hz,
    iterPartialAlong_eq_iteratedFDeriv e hV hf L hz]
  change iteratedFDeriv ℝ L.length (c • f) z _ = _
  rw [iteratedFDeriv_const_smul_apply ((hf.contDiffAt (hV.mem_nhds hz)).of_le (by simp))]
  rfl

theorem iterPartialAlong_neg {V : Set E} (hV : IsOpen V)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) (L : List ι) {z : E} (hz : z ∈ V) :
    iterPartialAlong e L (fun w => -f w) z = -iterPartialAlong e L f z := by
  rw [iterPartialAlong_eq_iteratedFDeriv e hV hf.neg L hz,
    iterPartialAlong_eq_iteratedFDeriv e hV hf L hz]
  change iteratedFDeriv ℝ L.length (-f) z _ = _
  rw [iteratedFDeriv_neg_apply]
  rfl

theorem iterPartialAlong_sub {V : Set E} (hV : IsOpen V)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    (L : List ι) {z : E} (hz : z ∈ V) :
    iterPartialAlong e L (fun w => f w - g w) z =
      iterPartialAlong e L f z - iterPartialAlong e L g z := by
  rw [iterPartialAlong_eq_iteratedFDeriv e hV (hf.sub hg) L hz,
    iterPartialAlong_eq_iteratedFDeriv e hV hf L hz,
    iterPartialAlong_eq_iteratedFDeriv e hV hg L hz]
  change iteratedFDeriv ℝ L.length (f - g) z _ = _
  rw [iteratedFDeriv_sub_apply
    ((hf.contDiffAt (hV.mem_nhds hz)).of_le (by simp))
    ((hg.contDiffAt (hV.mem_nhds hz)).of_le (by simp))]
  rfl

theorem iterPartialAlong_sum {κ : Type*} (s : Finset κ) {V : Set E} (hV : IsOpen V)
    {f : κ → E → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) V)
    (L : List ι) {z : E} (hz : z ∈ V) :
    iterPartialAlong e L (fun w => ∑ i ∈ s, f i w) z =
      ∑ i ∈ s, iterPartialAlong e L (f i) z := by
  rw [iterPartialAlong_eq_iteratedFDeriv e hV (ContDiffOn.sum hf) L hz,
    iteratedFDeriv_fun_sum_apply (fun i hi =>
      ((hf i hi).contDiffAt (hV.mem_nhds hz)).of_le (by simp)),
    _root_.sum_apply]
  exact Finset.sum_congr rfl fun i hi =>
    (iterPartialAlong_eq_iteratedFDeriv e hV (hf i hi) L hz).symm

/-- Apply the product rule at the indicated direction and retain the remaining
word. Permutation invariance makes this rule valid for any position. -/
theorem iterPartialAlong_cons_mul {V : Set E} (hV : IsOpen V)
    (i : ι) (L : List ι) {f g : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    {z : E} (hz : z ∈ V) :
    iterPartialAlong e (i :: L) (fun w => f w * g w) z =
      iterPartialAlong e L (fun w => partialAlong e i f w * g w) z +
      iterPartialAlong e L (fun w => f w * partialAlong e i g w) z := by
  have hperm : (i :: L).Perm (L ++ [i]) := (List.perm_append_singleton i L).symm
  rw [iterPartialAlong_perm e hV (hf.mul hg) hperm hz, iterPartialAlong_append]
  have hev : iterPartialAlong e [i] (fun w => f w * g w) =ᶠ[𝓝 z]
      fun w => partialAlong e i f w * g w + f w * partialAlong e i g w := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact partialAlong_mul e
      ((hf.contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp))
      ((hg.contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp)) i
  rw [iterPartialAlong_congr_nhds e L hev]
  exact iterPartialAlong_add e hV
    ((contDiffOn_partialAlong e hV hf i).mul hg)
    (hf.mul (contDiffOn_partialAlong e hV hg i)) L hz

end TruthMines.Core.Geometry.Lorentzian.Coordinate
