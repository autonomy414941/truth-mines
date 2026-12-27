module

public import TruthMines.Results.SymplecticTorus.Rigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable {w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- Contraction on a normal line against its invariant Kähler bivector, scaled
by the squared length of the starting vector in the quaternionic frame. -/
def contract (A : Action G V Λ) (w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) : V →ₗ[ℝ] ℝ :=
  w x (A.I x) + w (A.J x) (A.I (A.J x))

private def polar (A : Action G V Λ) (w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (z u v : V) : ℝ :=
  w u (A.I v) z + w v (A.I u) z + w (A.J u) (A.I (A.J v)) z + w (A.J v) (A.I (A.J u)) z

private lemma ThreeForm.rotI (hw : A.ThreeForm w) (z u v : V) :
    A.polar w z (A.I u) (A.I v) = A.polar w z u v := by
  have h (r : V) : A.J (A.I r) = -A.I (A.J r) := by rw [A.anti, neg_neg]
  simp only [polar, A.sqI, h, map_neg, LinearMap.neg_apply, neg_neg]
  rw [hw.skew (A.I u),hw.skew (A.I v),hw.skew (A.I (A.J u)),hw.skew (A.I (A.J v))]
  ring

private lemma rotJ (A : Action G V Λ) (w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (z u v : V) :
    A.polar w z (A.J u) (A.J v) = A.polar w z u v := by
  simp only [polar, A.sqJ, map_neg, LinearMap.neg_apply, neg_neg]
  ring

private lemma polar_neg (A : Action G V Λ) (w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (z u v : V) : A.polar w z u (-v) = -A.polar w z v u := by
  simp only [polar, map_neg, LinearMap.neg_apply]
  ring

variable [FiniteDimensional ℝ V]

private lemma ThreeForm.polar_scalar (hw : A.ThreeForm w) (hg : A.Mirror g)
    (hx : x ∈ A.normal g) (hn : x ≠ 0) (z : V)
    (hy : y ∈ A.normal g) : ⟪x,x⟫ * A.polar w z x y = ⟪x,y⟫ * A.polar w z x x := by
  refine hg.line_induction hx hn
    (P := fun u => ⟪x,x⟫ * A.polar w z x u = ⟪x,u⟫ * A.polar w z x x)
    rfl ?_ ?_ ?_ ?_ ?_ ?_ hy
  · have e := hw.rotI z x (A.I x)
    rw [A.sqI,polar_neg] at e
    rw [i_ortho, show A.polar w z x (A.I x) = 0 by linarith, mul_zero, zero_mul]
  · have e := A.rotJ w z x (A.J x)
    rw [A.sqJ,polar_neg] at e
    rw [j_ortho, show A.polar w z x (A.J x) = 0 by linarith, mul_zero, zero_mul]
  · have e := (hw.rotI z (A.J x) (A.J (A.I (A.J x)))).trans (A.rotJ w z x (A.I (A.J x)))
    rw [show A.J (A.I (A.J x)) = -A.I (A.J (A.J x)) by rw [A.anti (A.J x),neg_neg],
      A.sqJ, map_neg, A.sqI, neg_neg, polar_neg] at e
    rw [k_ortho, show A.polar w z x (A.I (A.J x)) = 0 by linarith, mul_zero, zero_mul]
  · simp [polar]
  · intro u v hu hv
    simp only [polar, map_add, LinearMap.add_apply, inner_add_right] at *
    linarith
  · intro c u hu
    simp only [polar, map_smul, LinearMap.smul_apply, smul_eq_mul, real_inner_smul_right] at *
    linear_combination c * hu

lemma ThreeForm.contract_eq (hw : A.ThreeForm w) (hg : A.Mirror g)
    (hx : x ∈ A.normal g) (hn : x ≠ 0) (hy : y ∈ A.normal g) (he : ⟪y,y⟫ = ⟪x,x⟫) :
    A.contract w y = A.contract w x := by
  ext z
  let P (u : V) := ∀ v ∈ A.normal g, ⟪x,x⟫ * A.polar w z u v = ⟪u,v⟫ * A.polar w z x x
  have h₀ : P x := fun _ hv => hw.polar_scalar hg hx hn z hv
  have hI (u : V) (hu : P u) : P (A.I u) := by
    intro v hv
    have h := hu _ (normal_I hv)
    rw [← hw.rotI z u (A.I v), A.sqI, polar_neg, show ⟪u,A.I v⟫ = -⟪A.I u,v⟫ by rw [i_skew,neg_neg]] at h
    have e : A.polar w z v (A.I u) = A.polar w z (A.I u) v := by unfold polar; ring
    rw [e] at h
    linarith
  have hJ (u : V) (hu : P u) : P (A.J u) := by
    intro v hv
    have h := hu _ (normal_J hv)
    rw [← rotJ A w z u (A.J v), A.sqJ, polar_neg, show ⟪u,A.J v⟫ = -⟪A.J u,v⟫ by rw [j_skew,neg_neg]] at h
    have e : A.polar w z v (A.J u) = A.polar w z (A.J u) v := by unfold polar; ring
    rw [e] at h
    linarith
  have hp : P y := by
    refine hg.line_induction hx hn (P := P) h₀ (hI _ h₀) (hJ _ h₀) (hI _ (hJ _ h₀)) ?_ ?_ ?_ hy
    · intro v _
      simp [polar]
    · intro u t hu ht v hv
      have a := hu v hv
      have b := ht v hv
      simp only [polar, map_add, LinearMap.add_apply, inner_add_left] at a b ⊢
      linarith
    · intro c u hu v hv
      have a := hu v hv
      simp only [polar, map_smul, LinearMap.smul_apply, smul_eq_mul, real_inner_smul_left] at a ⊢
      linear_combination c * a
  have h := hp y hy
  rw [he] at h
  have e := mul_left_cancel₀ (real_inner_self_pos.mpr hn).ne' h
  simp only [polar, contract, LinearMap.add_apply] at e ⊢
  linarith

lemma ThreeForm.contract_central (hw : A.ThreeForm w) (hg : A.Mirror g)
    (hx : x ∈ A.normal g) (hn : x ≠ 0) : A.Central g (A.contract w x) := by
  intro k hc _ v
  have hm : A.ρ k x ∈ A.normal (k*g*k⁻¹) := by
    rw [normal_conj]
    exact ⟨_, hx, rfl⟩
  rw [hc.eq, mul_inv_cancel_right] at hm
  conv_lhs => rw [← hw.contract_eq hg hx hn hm (A.iso k x x)]
  simp only [contract, LinearMap.add_apply, A.commI, A.commJ, hw.inv]

end TruthMines.Results.SymplecticTorus.Action
