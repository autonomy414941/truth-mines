module

public import TruthMines.Results.RingChiralObstruction.Statement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open TruthMines.Core.Geometry.Lorentzian

lemma tube_open : IsOpen tube := isOpen_Ioo.prod isClosed_singleton.isOpen_compl

lemma on_face {x : E} (hx : x ∈ U) : ((0,x) : A) ∈ tube :=
  ⟨⟨by norm_num,by norm_num⟩,hx⟩

namespace Collar

variable (H : Collar)

lemma gram_det (p : A) (hp : p ∈ tube) : (gram H.g p).det ≠ 0 := by
  intro z
  obtain ⟨v,hv,d⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  let u := axes.equivFun.symm v
  have ne : u ≠ 0 := (map_ne_zero_iff _ axes.equivFun.symm.injective).mpr hv
  have e : u = ∑ i, v i • axes i := axes.equivFun_symm_apply v
  have a (i : Ix) : H.g p (axes i) u = 0 := by
    rw [e,map_sum]
    have h : ∑ j, H.g p (axes i) (axes j) * v j = 0 := congrFun d i
    simpa [map_smul,smul_eq_mul,mul_comm] using h
  have b : H.g p u u = 0 := by
    calc
      _ = H.g p (∑ i, v i • axes i) u := by rw [← e]
      _ = 0 := by simp [sum_apply,a]
  exact (H.pos p hp u ne).ne b.symm

private lemma smooth_scalar_mul {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (w : B) {s : Set A} {f : A → ℝ} (h : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun y => f y • w) s :=
  h.smul_const w

lemma smoothΓ : ContDiffOn ℝ ∞ H.Γ tube := by
  have h (i j : Ix) : ContDiffOn ℝ ∞ (fun x => gram H.g x i j) tube :=
    (H.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have m := Coordinate.smooth_christoffel axes tube_open h H.gram_det
  unfold Γ
  refine ContDiffOn.add (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ContDiffOn.sum fun a _ => ?_) H.smoothP
  let K : A →L[ℝ] EndA := (coord i).smulRight ((coord j).smulRight (axes a))
  exact smooth_scalar_mul K (m a i j)

/-- The antisymmetric part of the connection is exactly that of P. -/
theorem torsion_free {p : A} (hp : p ∈ tube) (u v : A) :
    (H.Γ - H.P) p u v = (H.Γ - H.P) p v u := by
  have sym : ∀ y ∈ tube, (gram H.g y).IsSymm :=
    fun y hy => Matrix.ext fun i j => H.symm y hy _ _
  have e := Coordinate.christoffel_symm axes tube_open sym hp
  simp only [Pi.sub_apply,Γ,sub_apply,add_apply,add_sub_cancel_right,sum_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  rw [e,smul_comm ((coord j) u)]

open Real
variable {x : E}

lemma nonnegative (hx : x ∈ U) (u : A) : 0 ≤ H.g (0,x) u u := by
  by_cases hu : u = 0
  · simp [hu]
  exact (H.pos _ (on_face hx) u hu).le

lemma size_nonneg (x : E) (u : A) : 0 ≤ H.size x u := sqrt_nonneg _

lemma size_sq (hx : x ∈ U) (u : A) : H.size x u ^ 2 = H.g (0,x) u u :=
  sq_sqrt (H.nonnegative hx u)

lemma size_pos (hx : x ∈ U) {u : A} (e : u ≠ 0) : 0 < H.size x u :=
  sqrt_pos_of_pos (H.pos _ (on_face hx) u e)

lemma size_neg (x : E) (u : A) : H.size x (-u) = H.size x u := by
  simp [size]

lemma cauchy (hx : x ∈ U) (u v : A) :
    H.g (0,x) u v ≤ H.size x u * H.size x v := by
  by_cases hu : u = 0
  · simp [hu,size]
  by_cases hv : v = 0
  · simp [hv,size]
  have pos := mul_pos (H.size_pos hx hu) (H.size_pos hx hv)
  have e := H.nonnegative hx (H.size x v • u - H.size x u • v)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,
    H.symm _ (on_face hx) v u,← H.size_sq hx] at e
  apply le_of_mul_le_mul_left _ pos
  nlinarith

lemma triangle (hx : x ∈ U) (u v : A) :
    H.size x (u + v) ≤ H.size x u + H.size x v := by
  apply le_of_sq_le_sq _ (add_nonneg (H.size_nonneg ..) (H.size_nonneg ..))
  rw [H.size_sq hx, add_sq,H.size_sq hx,H.size_sq hx]
  simp only [map_add,add_apply,H.symm _ (on_face hx) v u]
  linarith [H.cauchy hx u v]

lemma triangle_sub (hx : x ∈ U) (u v : A) :
    H.size x (u - v) ≤ H.size x u + H.size x v := by
  rw [sub_eq_add_neg]
  simpa only [size_neg] using H.triangle hx u (-v)

end Collar

end TruthMines.Results.RingChiralObstruction
