/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateMixedTensorPullback
import Mathlib.Tactic.Ring

/-!
# Covariant tensor pullback at finite regularity

The lower-slot connection corrections of an arbitrary covariant tensor cancel
the differentiated Jacobian weights under the native Levi-Civita connection.
The same argument applies to the two-index tensors in vacuum constraint and
horizon rigidity calculations, with only a `C²` coordinate map.
-/

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped BigOperators ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A covariant tensor has one forward Jacobian factor for each covariant slot. -/
def lowerTensorPull (J : ι → ι → ℝ) (T : (κ → ι) → ℝ) (i : κ → ι) : ℝ :=
  ∑ j, lowerWeight J i j * T j

/-- Coordinate covariant derivative of a purely covariant tensor, with
one derivative direction and an arbitrary finite family of lower slots. -/
def coordinateCovariantLower (e : ι → E) (g : E → Matrix ι ι ℝ)
    (T : E → (κ → ι) → ℝ) (x : E) (a : ι) (i : κ → ι) : ℝ :=
  Coordinate.partialAlong e a (fun z => T z i) x -
    ∑ t, ∑ s, Coordinate.christoffel (Coordinate.partialAlong e) g x s a (i t) *
      T x (Function.update i t s)

/-- Pullback of a covariant tensor commutes with its Levi-Civita derivative.
Only differentiability of tensor components at the point in question is
required; the pullback relation need only hold in a neighborhood of that point. -/
theorem coordinateCovariantLower_pullback_c2
    (e : ι → E) (π : ι → E →L[ℝ] ℝ) (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ 2 F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, DifferentiableOn ℝ (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm) {g : E → Matrix ι ι ℝ}
    (hpb : ∀ z ∈ U, g z = (Coordinate.jacobian e π F z).transpose *
      G (F z) * Coordinate.jacobian e π F z)
    {x : E} (hx : x ∈ U) (hdg : (g x).det ≠ 0) (hdG : (G (F x)).det ≠ 0)
    {T T' : E → (κ → ι) → ℝ}
    (hT : ∀ j, DifferentiableAt ℝ (fun y => T y j) (F x))
    (hEq : ∀ᶠ z in 𝓝 x, ∀ i, T' z i =
      lowerTensorPull (fun k b => Coordinate.jacobian e π F z k b) (T (F z)) i)
    (a : ι) (i : κ → ι) :
    coordinateCovariantLower e g T' x a i =
      ∑ j, lowerWeight (fun k b => Coordinate.jacobian e π F x k b) i j *
        ∑ p, Coordinate.jacobian e π F x p a * coordinateCovariantLower e G T (F x) p j := by
  let J := fun z k b => Coordinate.jacobian e π F z k b
  let dJ := fun k b => Coordinate.partialAlong e a (fun z => J z k b) x
  let C := fun k b => Coordinate.christoffel (Coordinate.partialAlong e) g x k a b
  let A := fun k b => ∑ p, J x p a *
    Coordinate.christoffel (Coordinate.partialAlong e) G (F x) k p b
  let W := fun z (_ : ι) j => T (F z) j
  have hF : ContDiffAt ℝ 2 F x := hf.contDiffAt (hu.mem_nhds hx)
  have hFd : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  have hJdiff (k b : ι) : DifferentiableAt ℝ (fun z => J z k b) x := by
    unfold J Coordinate.jacobian Coordinate.partialAlong
    exact ((((π k).contDiff.contDiffAt.comp x hF).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hWdiff (k : ι) (j : κ → ι) : DifferentiableAt ℝ (fun z => W z k j) x :=
    (hT j).comp x hFd
  have hJ : ∀ k b, dJ k b = (∑ s, J x k s * C s b) - ∑ s, A k s * J x s b := by
    intro k b
    have he := Coordinate.christoffel_pullback_c2 e π hframe hu hv hf hm hG hs hpb hx hdg hdG k a b
    change dJ k b = (∑ s, J x k s * C s b) -
      ∑ p, ∑ s, Coordinate.christoffel (Coordinate.partialAlong e) G (F x) k p s *
        J x p a * J x s b at he
    rw [he]
    congr 1
    unfold A
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => by ring
  have hev : (fun z => T' z i) =ᶠ[𝓝 x] (fun z => lowerPull (J z) (W z) a i) := by
    filter_upwards [hEq] with z hz
    exact hz i
  have he := Coordinate.partialAlong_congr_nhds e hev a
  rw [partialAlong_lowerPull e hJdiff hWdiff] at he
  change Coordinate.partialAlong e a (fun z => T' z i) x =
    (∑ j, lowerWeight (J x) i j *
      Coordinate.partialAlong e a (fun z => T (F z) j) x) +
      ∑ t, ∑ j, omitWeight (J x) i j t * dJ (j t) (i t) * W x a j at he
  simp_rw [Coordinate.partialAlong_comp_at e π hframe hFd (hT _ ) a,
    derivative_weight_terms (J x) dJ C A (W x) hJ a] at he
  unfold coordinateCovariantLower
  rw [he]
  simp_rw [hEq.self_of_nhds, Finset.sum_sub_distrib]
  change _ - ∑ t, ∑ s, C s (i t) * lowerPull (J x) (W x) a (Function.update i t s) = _
  rw [add_sub_assoc, sub_right_comm, sub_self, zero_sub, ← sub_eq_add_neg]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  unfold A W
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ j, ∑ t, ∑ s, ∑ p, lowerWeight (J x) i j *
        (J x p a * Coordinate.christoffel (Coordinate.partialAlong e) G (F x) s p (j t) *
          T (F x) (Function.update j t s)) := Finset.sum_comm
    _ = ∑ j, ∑ t, ∑ p, ∑ s, lowerWeight (J x) i j *
        (J x p a * Coordinate.christoffel (Coordinate.partialAlong e) G (F x) s p (j t) *
          T (F x) (Function.update j t s)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ j, ∑ p, ∑ t, ∑ s, lowerWeight (J x) i j *
        (J x p a * Coordinate.christoffel (Coordinate.partialAlong e) G (F x) s p (j t) *
          T (F x) (Function.update j t s)) := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

section TwoSlots

/-- The ordinary covariant derivative of a two-index covariant matrix field. -/
def coordinateCovariantTwo (e : ι → E) (g T : E → Matrix ι ι ℝ)
    (x : E) (a b c : ι) : ℝ :=
  Coordinate.partialAlong e a (fun y => T y b c) x -
    (∑ s, Coordinate.christoffel (Coordinate.partialAlong e) g x s a b * T x s c) -
    (∑ s, Coordinate.christoffel (Coordinate.partialAlong e) g x s a c * T x b s)

private lemma coordinateCovariantLower_two (e : ι → E) (g T : E → Matrix ι ι ℝ)
    (x : E) (a : ι) (i : Fin 2 → ι) :
    coordinateCovariantLower e g (fun z j => T z (j 0) (j 1)) x a i =
      coordinateCovariantTwo e g T x a (i 0) (i 1) := by
  unfold coordinateCovariantLower coordinateCovariantTwo
  simp [Fin.sum_univ_two, Function.update]
  ring

omit [DecidableEq ι] in
private lemma sum_fin_two_lower (f : (Fin 2 → ι) → ℝ) :
    (∑ j, f j) = ∑ b, ∑ c, f ![b, c] := by
  simp_rw [sum_fin_cons]
  simp only [Fintype.sum_unique]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by congr 1

omit [DecidableEq ι] in
private lemma lowerTensorPull_two (J P : Matrix ι ι ℝ) (i : Fin 2 → ι) :
    lowerTensorPull (fun k b => J k b) (fun j => P (j 0) (j 1)) i =
      (J.transpose * P * J) (i 0) (i 1) := by
  rw [Coordinate.pullback_entry]
  unfold lowerTensorPull lowerWeight
  simp_rw [sum_fin_two_lower, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- Matrix form of covariant derivative naturality for two covariant indices.
The map is `C²`, the metric is differentiable on its chart, and the tensor
is differentiable at the image point. No symmetry of the tensor is assumed. -/
theorem coordinateCovariantTwo_pullback_c2
    (e : ι → E) (π : ι → E →L[ℝ] ℝ) (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ 2 F U) (hm : MapsTo F U V)
    {G P : E → Matrix ι ι ℝ} (hG : ∀ i j, DifferentiableOn ℝ (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm)
    {x : E} (hx : x ∈ U) (hdG : (G (F x)).det ≠ 0)
    (hdJ : (Coordinate.jacobian e π F x).det ≠ 0)
    (hP : ∀ i j, DifferentiableAt ℝ (fun y => P y i j) (F x)) (a b c : ι) :
    let J := Coordinate.jacobian e π F
    coordinateCovariantTwo e
      (fun z => (J z).transpose * G (F z) * J z)
      (fun z => (J z).transpose * P (F z) * J z) x a b c =
      ∑ s, ∑ p, ∑ q, coordinateCovariantTwo e G P (F x) s p q *
        J x s a * J x p b * J x q c := by
  intro J
  have hdg : ((J x).transpose * G (F x) * J x).det ≠ 0 := by
    simp only [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hdJ hdG) hdJ
  have hEq : ∀ᶠ z in 𝓝 x, ∀ i : Fin 2 → ι,
      ((J z).transpose * P (F z) * J z) (i 0) (i 1) =
        lowerTensorPull (fun k b => J z k b) (fun j => P (F z) (j 0) (j 1)) i :=
    Filter.Eventually.of_forall fun z i => (lowerTensorPull_two (J z) (P (F z)) i).symm
  have h := coordinateCovariantLower_pullback_c2 e π hframe hu hv hf hm hG hs
    (fun _ _ => rfl) hx hdg hdG (fun j => hP (j 0) (j 1)) hEq a (![b, c] : Fin 2 → ι)
  simp_rw [coordinateCovariantLower_two, sum_fin_two_lower, lowerWeight, Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ p, ∑ s, ∑ q, (J x p b * J x q c) *
        (J x s a * coordinateCovariantTwo e G P (F x) s p q) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ s, ∑ p, ∑ q, (J x p b * J x q c) *
        (J x s a * coordinateCovariantTwo e G P (F x) s p q) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => by ring

end TwoSlots

end TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
