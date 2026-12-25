-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Depth

/-!
# Local approximation by Fourier truncation

The estimate is stated in absolute error, as required by resampling. Grouping
the bits into words does not increase the number of coordinates needed by
each summand.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Switch
open Finset
open scoped BigOperators
noncomputable section
variable {A U : Type} [Fintype A] [DecidableEq A] {d n w M R k K : ℕ}

namespace Walsh

def high (d : ℕ) (f : Cube A → ℝ) (s : Cube A) : ℝ :=
  if d < (supp s).card then hat f s else 0

def approx (d : ℕ) (f : Cube A → ℝ) : Cube A → ℝ :=
  synth (fun s ↦ hat f s - high d f s)

lemma approx_local (d : ℕ) (f : Cube A → ℝ) : Local d (approx d f) := by
  unfold approx synth
  apply LocalSum.sum
  intro s
  by_cases h : d < (supp s).card
  · simp only [high,h,ite_true,sub_self,zero_mul]
    exact .const _ _ _
  · refine .atom _ (supp s) (le_of_not_gt h) ?_
    intro x y he
    congr 1
    apply prod_congr rfl
    intro a _
    by_cases ha : s a
    · rw [he a (mem_filter.mpr ⟨mem_univ _,ha⟩)]
    · simp [sign,ha]

lemma approx_err (d : ℕ) (f : Cube A → ℝ) :
    (𝔼 x, (approx d f x - f x)^2) = tail f d := by
  have he (x : Cube A) : approx d f x - f x = -synth (high d f) x := by
    have hh := inversion f x
    unfold approx synth at *
    simp only [sub_mul,sum_sub_distrib,hh]
    ring
  simp only [he,neg_sq,synth_norm]
  unfold tail
  apply sum_congr rfl
  intro s _
  unfold high
  split <;> simp

end Walsh

lemma mean_abs_sq {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, |f x|)^2 ≤ 𝔼 x, (f x)^2 := by
  let m := 𝔼 x, |f x|
  have he (x : X) : 0 ≤ (f x)^2 - 2 * m * |f x| + m^2 := by
    nlinarith only [sq_nonneg (|f x| - m),sq_abs (f x)]
  have h := expect_nonneg (s := univ) (fun x _ ↦ he x)
  rw [expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const] at h
  unfold m at h
  linarith

/-- No uniformity, gate count inside a test, or bound on the input dimension
is required in addition to the displayed finite hypotheses. -/
theorem Shallow.approximation {g : Cube U → Bool} (h : Shallow w M n g) (hw : 1 ≤ w)
    (hK : w^(n+1) * k ≤ K) (hr : price K ≤ R)
    {D : Gates A U} (hd : ∀ u, FullQuery k (D u))
    {ε : ℝ} (he : 0 ≤ ε) (he' : (amp M R n : ℝ) * (1 / (2:ℝ)^k) ≤ ε^2) :
    ∃ p : Cube A → ℝ, Local (degree R K n) p ∧
      (𝔼 x, |p x - yes (chain D g x)|) ≤ ε := by
  let f (x : Cube A) := yes (chain D g x)
  let d := degree R K n
  refine ⟨Walsh.approx d f,Walsh.approx_local d f,?_⟩
  have hs := h.tail_bound hw hK hr le_rfl D hd
  have hh := mean_abs_sq (fun x ↦ Walsh.approx d f x - f x)
  rw [Walsh.approx_err] at hh
  have hx := (hh.trans hs).trans he'
  change (𝔼 x, |Walsh.approx d f x - f x|) ≤ ε
  nlinarith only [he,hx]

section Words
variable {B L : Type} [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L]

def pack : Cube (B × L) ≃ (B → Cube L) where
  toFun x b l := x (b,l)
  invFun z a := z a.1 a.2
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype B] [Fintype L] [DecidableEq L] in
lemma packed_local {p : Cube (B × L) → ℝ} (h : Local d p) :
    LocalSum (fun _ : B ↦ Cube L) d (fun z ↦ p (pack.symm z)) := by
  induction h with
  | atom f t ht hf =>
    refine .atom _ (t.image Prod.fst) (card_image_le.trans ht) ?_
    intro z z' he
    apply hf
    intro a ha
    exact congrFun (he a.1 (mem_image_of_mem _ ha)) a.2
  | add _ _ ih ig => exact ih.add ig

lemma pack_approx {f : (B → Cube L) → ℝ} {ε : ℝ}
    (h : ∃ p, Local d p ∧ (𝔼 x, |p x - f (pack x)|) ≤ ε) :
    ∃ p, LocalSum (fun _ : B ↦ Cube L) d p ∧ (𝔼 z, |p z - f z|) ≤ ε := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨_,packed_local hp,le_trans (le_of_eq ?_) he⟩
  exact Fintype.expect_equiv pack.symm _ _ (fun _ ↦ rfl)

end Words
end
end TruthMines.Results.BooleanOracle.Switch
