module

public import TruthMines.Results.OddTensorRank.Convolution

/-!
# Sampling placements for polynomial multiplication

Instead of symmetrizing the polynomial multiplication tensor itself,
average its logarithmic price over independent, identically distributed
choices of sites. Each input and the output have the same expected wire
distance. Swapping the two leaves every expected shift price unchanged.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor

namespace TruthMines.OddTensorRank

variable {K S J I : Type} [Field K] [Fintype J] {p : Price K S}

/-- A finite probability distribution on sites of joint width at most one. -/
structure Sample (p : Price K S) (J : Type) [Fintype J] where
  x : J → S
  w : J → ℝ
  nn : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1
  width : p.width x ≤ 1

namespace Sample

open Convolution

variable (s : Sample p J)

def delta : ℝ := ∑ i, ∑ j, s.w i * s.w j * p.d (s.x i) (s.x j)

def weight {A : Type} [Fintype A] (y : A → J) : ℝ := ∏ i, s.w (y i)

theorem weight_nn {A : Type} [Fintype A] (y : A → J) : 0 ≤ s.weight y :=
  Finset.prod_nonneg fun _ _ => s.nn _

theorem weight_total (A : Type) [Fintype A] [DecidableEq A] :
    ∑ y : A → J, s.weight y = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ => J) (fun _ : A => s.w)]
  simp [s.total]

theorem permute {A : Type} [Fintype A] [DecidableEq A]
    (e : A ≃ A) (f : (A → J) → ℝ) :
    ∑ y, s.weight y * f (y ∘ e) = ∑ y, s.weight y * f y := by
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl J)) _ _ fun y => ?_
  change s.weight y * f (y ∘ e) = s.weight (y ∘ e) * f (y ∘ e)
  exact congrArg (· * f (y ∘ e)) (e.prod_comp (fun i => s.w (y i))).symm

variable [Fintype I] [DecidableEq I]

theorem mean_distance (i : I) :
    ∑ y : Option I → J, s.weight y * p.d (s.x (y (some i))) (s.x (y none)) = s.delta := by
  let R := {j : I // j ≠ i}
  let e : (Option I → J) ≃ J × J × (R → J) :=
    Equiv.piOptionEquivProd.trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt i fun _ => J))
  let f (z : J × J × (R → J)) :=
    (s.w z.1 * s.w z.2.1 * p.d (s.x z.1) (s.x z.2.1)) * s.weight z.2.2
  calc
    _ = ∑ z, f z := by
      refine Fintype.sum_equiv e _ _ fun y => ?_
      change s.weight y * _ = s.w (y none) * s.w (y (some i)) *
        p.d (s.x (y none)) (s.x (y (some i))) * s.weight (fun j : R => y (some j.val))
      unfold weight
      rw [Fintype.prod_option, Fintype.prod_eq_mul_prod_subtype_ne _ i, p.d_symm]
      ring
    _ = _ := by
      simp only [Fintype.sum_prod_type, f, ← Finset.mul_sum, weight_total, mul_one, delta]

/-- Expected logarithmic price with input degrees bounded by `D`. -/
def cost (D : I → ℕ) : ℝ := ∑ y : Option I → J, s.weight y * p (tensor K (s.x ∘ y) D).obj

theorem cost_nn (D : I → ℕ) : 0 ≤ s.cost D :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (s.weight_nn _) (p.nonneg _)

theorem cost_le [Infinite K] (D : I → ℕ) :
    s.cost D ≤ Real.logb 2 ((∑ i, D i : ℕ) + (1:ℝ)) := by
  have hw (y : Option I → J) : p.width (s.x ∘ y) ≤ 1 :=
    (p.width_mono (Set.range_comp_subset_range _ _)).trans s.width
  refine (Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    mul_le_mul_of_nonneg_left (upper p _ D (hw y)) (s.weight_nn y))).trans_eq ?_
  rw [← Finset.sum_mul, weight_total, one_mul]

abbrev line (D : I → ℕ) (i : I) (y : Option I → J) :=
  inputs (sites i (s.x ∘ y)) (rest i D)

def value (D : I → ℕ) (i : I) (r : ℕ) : ℝ :=
  ∑ y : Option I → J, s.weight y *
    p ((s.line D i y).shift K (s.x (y (some i))) (s.x (y none)) r).obj

theorem start (D : I → ℕ) (i : I) :
    s.cost D = s.value D i (D i + 1) := by
  unfold cost value
  exact Finset.sum_congr rfl fun y _ => congrArg (s.weight y * ·) (Convolution.split p _ D i)

theorem step (D : I → ℕ) (i : I) (r : ℕ) :
    s.cost (Function.update D i r) = s.value D i (r + 1) := by
  rw [s.start _ i, Function.update_self]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact congrArg (fun E => s.weight y * p ((inputs (sites i (s.x ∘ y)) E).shift
    K (s.x (y (some i))) (s.x (y none)) (r + 1)).obj) (rest_update i D r)

theorem flip (D : I → ℕ) (i : I) (r : ℕ) :
    (∑ y : Option I → J, s.weight y *
      p ((s.line D i y).shift K (s.x (y none)) (s.x (y (some i))) r).obj) =
      s.value D i r := by
  let e := Equiv.swap (some i) (none : Option I)
  unfold value
  rw [← s.permute e]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : s.line D i (y ∘ e) = s.line D i y := by
    unfold line
    rw [← Function.comp_assoc, sites_flip]
  rw [h]
  simp [e]

theorem binary (D : I → ℕ) (i : I) {n : ℕ} (hn : 0 < n) (θ : ℝ)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    s.delta * entropy (fun j : Bool => if j then 1 - θ else θ) +
      (θ * s.value D i (n+2) + (1 - θ) * s.value D i n) ≤
      s.value D i (n+1) + s.delta := by
  rw [← s.mean_distance i]
  simp only [value, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_left
    ((s.line D i y).two_blocks p (s.x (y (some i))) (s.x (y none)) hn θ hθ hθ')
    (s.weight_nn y)
  linarith only [h]

theorem triple (D : I → ℕ) (i : I) {r : ℕ} (hr : 0 < r) :
    s.delta * Real.logb 2 3 + s.value D i r ≤
      s.value D i (3*r + ∑ j, rest i D j) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ => mul_le_mul_of_nonneg_left
    ((s.line D i y).tripling p (s.x (y (some i))) (s.x (y none)) hr) (s.weight_nn y)
  rw [show s.value D i r = (2 * s.value D i r + s.value D i r) / 3 by ring]
  conv_lhs => arg 2; arg 1; arg 2; rw [← s.flip]
  rw [← s.mean_distance i]
  simp only [value, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  refine le_trans (Finset.sum_le_sum (fun y _ => le_of_eq ?_)) h
  ring

end Sample
end TruthMines.OddTensorRank
