module

public import TruthMines.Results.SymplecticTorus.Adjacent
public import TruthMines.Results.SymplecticTorus.Contraction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable {w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

lemma Adjacent.opposite (p : A.Adjacent g h) (hx : x ∈ A.normal g) :
    A.ρ g (A.move h x) = A.move h x - x := by
  have e := p.left _ hx
  rw [move_apply] at e
  rw [eq_sub_iff_add_eq, add_comm]
  exact (sub_eq_iff_eq_add.mp e).symm

lemma ThreeForm.last (hw : A.ThreeForm w) (x y : V) : w x y y = 0 := by
  rw [hw.cyc, hw.diag]

/-- Along two adjacent lines, putting the last input on the second line
still gives an alternating trilinear form on the first. -/
lemma ThreeForm.repeat (hw : A.ThreeForm w) (p : A.Adjacent g h)
    (hx : x ∈ A.normal g) (hy : y ∈ A.normal g) : w x y (A.move h y) = 0 := by
  have e₁ := hw.inv h x y (A.move h y)
  have e₂ := hw.inv g (A.move h x) y (A.move h y)
  rw [p.dst.minus (A.move_mem h y), show A.ρ h x = x - A.move h x by rw [move_apply]; abel,
    show A.ρ h y = y - A.move h y by rw [move_apply]; abel] at e₁
  rw [p.opposite hx,p.src.minus hy,p.opposite hy] at e₂
  simp only [map_neg, map_sub, LinearMap.sub_apply, LinearMap.neg_apply, hw.last] at e₁ e₂
  linarith

lemma ThreeForm.exch (hw : A.ThreeForm w) (p : A.Adjacent g h)
    (hx : x ∈ A.normal g) (hy : y ∈ A.normal g) (hz : z ∈ A.normal g) :
    w x y (A.move h z) = -w x z (A.move h y) := by
  have e := hw.repeat p hx ((A.normal g).add_mem hy hz)
  simp only [map_add, LinearMap.add_apply,hw.repeat p hx hy, hw.repeat p hx hz] at e
  linarith

variable [FiniteDimensional ℝ V]

lemma ThreeForm.contract_detect (hw : A.ThreeForm w) (p : A.Adjacent g h)
    (hx : x ∈ A.normal g) (hn : x ≠ 0) (hz : A.contract w x = 0)
    (hy : y ∈ A.normal g) (hu : z ∈ A.normal g) :
    w x y (A.move h z) = 0 := by
  have hi := normal_I hx
  have hj := normal_J hx
  have hk := normal_I hj
  have h₀ (v : V) : w x (A.I x) v + w (A.J x) (A.I (A.J x)) v = 0 :=
    LinearMap.congr_fun hz v
  have h₁ : w x (A.I x) (A.move h x) = 0 := by
    rw [hw.skew,hw.repeat p hi hx,neg_zero]
  have h₂ : w x (A.I x) (A.move h (A.J x)) = 0 := by
    have e := h₀ (A.move h (A.J x))
    rw [hw.skew (A.J x),hw.repeat p hk hj,neg_zero,add_zero] at e
    exact e
  have h₃ : w x (A.I x) (A.move h (A.I (A.J x))) = 0 := by
    have e := h₀ (A.move h (A.I (A.J x)))
    rw [hw.repeat p hj hk,add_zero] at e
    exact e
  have h₄ : w x (A.J x) (A.move h (A.I (A.J x))) = 0 := by
    have e := h₀ (A.move h x)
    rw [h₁,zero_add,hw.exch p hj hk hx, hw.skew (A.J x),neg_neg] at e
    exact e
  have all (u : V) (hv : u ∈ A.normal g)
      (a : w x u (A.move h (A.I x)) = 0)
      (b : w x u (A.move h (A.J x)) = 0)
      (c : w x u (A.move h (A.I (A.J x))) = 0) : w x u (A.move h z) = 0 := by
    refine p.src.mirror.line_induction hx hn (P := fun v => w x u (A.move h v) = 0)
      ?_ a b c (by simp) ?_ ?_ hu
    · rw [hw.skew, hw.repeat p hv hx,neg_zero]
    · intro r s hr hs
      rw [map_add,map_add,hr,hs,add_zero]
    · intro r s hs
      rw [map_smul,map_smul,hs,smul_zero]
  refine p.src.mirror.line_induction hx hn (P := fun v => w x v (A.move h z) = 0)
    (hw.diag _ _) (all _ hi (hw.repeat p hx hi) h₂ h₃)
    (all _ hj ?_ (hw.repeat p hx hj) h₄) (all _ hk ?_ ?_ (hw.repeat p hx hk))
    (by simp) ?_ ?_ hy
  · rw [hw.exch p hx hj hi,h₂,neg_zero]
  · rw [hw.exch p hx hk hi,h₃,neg_zero]
  · rw [hw.exch p hx hk hj,h₄,neg_zero]
  · intro u v hv hv'
    rw [map_add,LinearMap.add_apply,hv,hv',add_zero]
  · intro r s hs
    rw [map_smul,LinearMap.smul_apply,hs,smul_zero]

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma ThreeForm.nonzero_contract (hw : A.ThreeForm w) (ht : A.hasThird)
    (hg : A.Mirror g) : ∃ u ∈ A.normal g, u ≠ 0 ∧ A.contract w u ≠ 0 ∧ A.Central g (A.contract w u) := by
  obtain ⟨x,hx,y,hy,hn⟩ := hw.some_pair hg
  have hx' : x ≠ 0 := by rintro rfl; exact hn (by simp)
  refine ⟨x,hx,hx', ?_, hw.contract_central hg hx hx'⟩
  · intro hz
    obtain ⟨h,p,v,hv,he⟩ := (hw.pair_test hg hx hy hn).exists_adjacent ht
    have e := hw.contract_detect p hx hx' hz hy (A.move_mem g v)
    rw [p.right _ hv] at e
    exact he e

end TruthMines.Results.SymplecticTorus.Action
