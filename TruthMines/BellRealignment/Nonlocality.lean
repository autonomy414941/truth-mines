import TruthMines.BellRealignment.Scale

/-!
# Multi-copy nonlocality from realignment

For the unnormalized output of a pair of local maps, test the trace norm
of the realignment matrix against the trace of the output. We use the dual
form of the test, exhibiting a contraction with strictly larger pairing.
The original state violates finite binary-output Bell inequalities for
every sufficiently large number of copies. No communication, conditioning,
or shared resource besides those copies occurs in the strategy.
-/
noncomputable section
namespace TruthMines.BellRealignment
open Finset Matrix Filter
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- Computable cross-norm or realignment test in operator-norm dual form. -/
def Detected (τ : Bipartite C D) : Prop :=
  ∃ W : Witness C D, Contraction W ∧ τ.trace.re < ‖score τ W‖

lemma rotate {τ : Bipartite C D} (h : Detected τ) (hp : 0 < τ.trace.re) :
    ∃ (W : Witness C D) (r : ℝ), Contraction W ∧ τ.trace.re < r ∧ score τ W = (r : ℂ) := by
  obtain ⟨W, hw, hr⟩ := h
  let z := score τ W
  have hn : 0 < ‖z‖ := hp.trans hr
  let u := conj z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    simp [u, div_self hn.ne']
  refine ⟨fun i j => u * W i j, ‖z‖, ?_, hr, ?_⟩
  · intro v
    simpa only [contract, mul_assoc, ← mul_sum, norm_mul, hu, one_mul] using hw v
  · change (∑ i, ∑ j, u * W i j * realign τ i j) = _
    simp only [mul_assoc, ← mul_sum]
    change u * z = (‖z‖ : ℂ)
    unfold u
    rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀]
    exact_mod_cast hn.ne'

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- A successful realignment test after any fixed local filters suffices,
irrespective of how small the joint success probability is. Failures are
included in the no outcomes of the binary measurements. -/
theorem filtered_nonlocality [Nonempty C] [Nonempty D]
    {ρ : Bipartite A B} (hρ : State ρ) (U : Matrix C A ℂ) (V : Matrix D B ℂ)
    (hu : LocalMap U) (hv : LocalMap V) (hs : 0 < (transform ρ U V).trace.re)
    (h : Detected (transform ρ U V)) :
    ∀ᶠ n : ℕ in atTop, Violates (copies ρ n) := by
  let τ := transform ρ U V
  have hp : τ.PosSemidef := hρ.1.mul_mul_conjTranspose_same _
  have hτ : (τ.trace.re : ℂ) = τ.trace :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
      (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm)
  obtain ⟨W, r, hW, hr, he⟩ := rotate h hs
  filter_upwards [scales C D hs hr] with n hn
  obtain ⟨t, δ, ht, hd, hd', ha, hb, hgap⟩ := hn
  refine ⟨Question (Words C n), Question (Words D n), inferInstance, inferInstance,
    fun x => pull (tensor U n) (probe x), fun y => pull (tensor V n) (probe y),
    bell (witnessPower W n) t, 3 * t^2 * δ, fun x => pull_effect (hu.power n) (probe_effect x),
    fun y => pull_effect (hv.power n) (probe_effect y), classical (hW.power n) ht hd hd' ha hb, ?_⟩
  have hpos : (copies τ n).PosSemidef := by
    unfold τ
    rw [← transform_copies]
    exact (hρ.copies_state n).1.mul_mul_conjTranspose_same _
  have htr : (copies τ n).trace.re = τ.trace.re ^ n := by
    rw [copies_trace]
    exact congrArg Complex.re ((congrArg (· ^ n) hτ.symm).trans (Complex.ofReal_pow _ n).symm)
  rw [table_pull, transform_copies, quantum hpos, score_power, he, ← Complex.ofReal_pow,
    Complex.ofReal_re, htr]
  exact hgap

/-- All states violating the realignment criterion are multi-copy Bell nonlocal. -/
theorem realignment_nonlocality [Nonempty A] [Nonempty B]
    {ρ : Bipartite A B} (hρ : State ρ) (h : Detected ρ) :
    ∀ᶠ n : ℕ in atTop, Violates (copies ρ n) := by
  have hi (I : Type) [Fintype I] [DecidableEq I] : LocalMap (1 : Matrix I I ℂ) := by
    simp [LocalMap, PosSemidef.zero]
  have hid : transform ρ (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) = ρ := by
    simp [transform]
  exact filtered_nonlocality hρ 1 1 (hi A) (hi B)
    (by rw [hid, hρ.2]; norm_num) (by rwa [hid])

end TruthMines.BellRealignment
