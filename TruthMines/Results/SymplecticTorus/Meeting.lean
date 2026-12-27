module

public import TruthMines.Results.SymplecticTorus.Neighbors
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


variable {k : G} {v : V} {a : ℝ}

lemma Overlap.move_norm (p : A.Overlap g h a) (hg : A.Scale g 4)
    (hy : y ∈ A.normal h) : ⟪A.move g y,A.move g y⟫ = 4*a * ⟪y,y⟫ := by
  rw [hg.two_proj, real_inner_smul_left,real_inner_smul_right,proj_norm p.right hy]
  ring

omit [FiniteDimensional ℝ V] in
lemma move_rho (A : Action G V Λ) (g : G) (x : V) :
    A.ρ g x = x - A.move g x := by rw [move_apply]; abel

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- An inactive line meeting the base line at a nonzero, non-right angle
would have to be orthogonal to every active displacement. -/
lemma FixedVector.inactive (hv : A.FixedVector g v) (ht : A.hasThird)
    (p : A.Overlap g k a) (hk : A.Mirror k) (he : A.move k v = 0)
    (hh : A.Mirror h) (hn : A.move h v ≠ 0) : A.move k (A.move h v) = 0 := by
  have q := hv.adjacent ht hh hn
  have sk := involutions ht hk
  have hi := mem_perp_iff.mp (mem_perp_move.mpr he)
  have h₁ : A.move (k*h*k⁻¹) v = A.ρ k (A.move h v) := by
    rw [move_conjugate, sk.inv_eq, hi]
  have h₂ : A.move (h*k*h⁻¹) v = -A.ρ h (A.move k (A.move h v)) := by
    rw [move_conjugate, q.dst.inv_eq, move_rho A h v, map_sub, he, zero_sub, map_neg]
  by_contra ne
  have hn' : A.move (k*h*k⁻¹) v ≠ 0 := by
    rw [h₁]; exact (A.ρ k).map_ne_zero_iff.mpr hn
  have hn'' : A.move (h*k*h⁻¹) v ≠ 0 := by
    rw [h₂,neg_ne_zero]; exact (A.ρ h).map_ne_zero_iff.mpr ne
  have len := hv.length ht hh (hk.conj h) hn hn''
  rw [h₂,inner_neg_left,inner_neg_right,neg_neg,A.iso] at len
  have hnorm := p.move_norm q.src (A.move_mem k (A.move h v))
  rw [len] at hnorm
  have pos := real_inner_self_pos.mpr hn
  have sign := hv.sign ht q (hv.adjacent ht (hh.conj k) hn') hn
  rw [h₁, move_rho A k, map_sub] at sign
  rcases sign with e | e
  · have e' : A.move g (A.move k (A.move h v)) = 0 := sub_eq_self.mp e
    rw [e', inner_zero_left] at hnorm
    exact (mul_pos (mul_pos (by norm_num) p.pos) pos).ne hnorm
  · have e' : A.move g (A.move k (A.move h v)) = (2:ℝ) • A.move g (A.move h v) := by
      rw [two_smul]
      rw [sub_eq_iff_eq_add] at e
      calc
        _ = A.move g (A.move h v) + (-A.move g (A.move h v) +
            A.move g (A.move k (A.move h v))) := by abel
        _ = _ := by rw [← e]
    rw [e',real_inner_smul_left,real_inner_smul_right,q.symm.norm (A.move_mem h v)] at hnorm
    linarith [mul_lt_mul_of_pos_right p.lt pos]

lemma FixedVector.meeting (hv : A.FixedVector g v) (ht : A.hasThird)
    (p : A.Overlap g k a) (hk : A.Mirror k) : A.Adjacent g k := by
  apply hv.adjacent ht hk
  intro he
  obtain ⟨h,hh,hn⟩ := hv.some_move
  have q := hv.adjacent ht hh hn
  have h₁ := hv.inactive ht p hk he hh hn
  have hn' : A.move (g*h*g⁻¹) v ≠ 0 := by
    rw [move_conjugate,q.src.inv_eq,hv.self]
    exact (A.ρ g).map_ne_zero_iff.mpr hn
  have h₂ := hv.inactive ht p hk he (hh.conj g) hn'
  rw [move_conjugate,q.src.inv_eq,hv.self,move_rho A g,map_sub,h₁,zero_sub,neg_eq_zero] at h₂
  have h₃ := p.composite q.src (involutions ht hk) (A.move_mem g (A.move h v))
  rw [h₂,map_zero] at h₃
  have nh : A.move g (A.move h v) ≠ 0 := by
    intro e
    exact hn (by rw [← q.right _ (A.move_mem h v),e,map_zero])
  exact smul_ne_zero (mul_pos (by norm_num : (0:ℝ) < 4) p.pos).ne' nh h₃.symm

end TruthMines.Results.SymplecticTorus.Action
