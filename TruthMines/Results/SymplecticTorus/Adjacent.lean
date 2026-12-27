module

public import TruthMines.Results.SymplecticTorus.Rigidity
import Mathlib.Tactic.Module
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


/-- The two difference operators identify the lines isometrically. -/
structure Adjacent (A : Action G V Λ) (g h : G) : Prop where
  src : A.Scale g 4
  dst : A.Scale h 4
  left : ∀ u ∈ A.normal g, A.move g (A.move h u) = u
  right : ∀ u ∈ A.normal h, A.move h (A.move g u) = u

omit [FiniteDimensional ℝ V] in
lemma Adjacent.symm (p : A.Adjacent g h) : A.Adjacent h g :=
  ⟨p.dst, p.src, p.right, p.left⟩

lemma Overlap.adjacent (p : A.Overlap g h (1/4)) (hg : A.Scale g 4) (hh : A.Scale h 4) :
    A.Adjacent g h := by
  refine ⟨hg, hh, ?_, ?_⟩
  · intro u hu
    rw [hh.two_proj, hg.two_proj, map_smul, p.left u hu]
    module
  · intro u hu
    rw [hg.two_proj, hh.two_proj, map_smul, p.right u hu]
    module

omit [FiniteDimensional ℝ V] in
lemma Adjacent.transport (p : A.Adjacent g h) (hx : x ∈ A.normal g) :
    A.ρ (g*h) x = -A.move h x := by
  have e := p.left _ hx
  rw [move_apply, move_apply, map_sub, p.src.minus hx] at e
  rw [rho_mul, move_apply]
  calc
    _ = (x - A.ρ h x - (-x - A.ρ g (A.ρ h x))) - x + (A.ρ h x - x) := by abel
    _ = _ := by rw [e]; abel

lemma Scale.eq_of_maps {a : G} (hg : A.Scale g 4) (hh : A.Scale h 4)
    (hf : ∀ v ∈ A.normal g, A.ρ a v ∈ A.normal h) : a*g*a⁻¹ = h := by
  have he : A.normal (a*g*a⁻¹) = A.normal h := by
    apply Submodule.eq_of_le_of_finrank_eq _ ((hg.mirror.conj a).dim.trans hh.mirror.dim.symm)
    rw [normal_conj]
    rintro _ ⟨v,hv,rfl⟩
    exact hf v hv
  apply A.faithful
  ext v
  rw [(hg.conj a).reflect, hh.reflect, proj_eq_of_normal_eq he]

lemma Adjacent.conjugate (p : A.Adjacent g h) : (g*h)*g*(g*h)⁻¹ = h :=
  p.src.eq_of_maps p.dst fun v hv => by
    rw [p.transport hv]
    exact (A.normal h).neg_mem (A.move_mem h v)

omit [FiniteDimensional ℝ V] in
lemma Adjacent.norm (p : A.Adjacent g h) (hx : x ∈ A.normal g) :
    ⟪A.move h x, A.move h x⟫ = ⟪x,x⟫ := by
  simpa only [p.transport hx, inner_neg_left, inner_neg_right, neg_neg] using A.iso (g*h) x x

omit [FiniteDimensional ℝ V] in
lemma Adjacent.conj (p : A.Adjacent g h) (k : G) :
    A.Adjacent (k*g*k⁻¹) (k*h*k⁻¹) := by
  refine ⟨p.src.conj k, p.dst.conj k, ?_, ?_⟩
  · rw [normal_conj]
    rintro _ ⟨u,hu,rfl⟩
    change A.move _ (A.move _ (A.ρ k u)) = A.ρ k u
    rw [move_conj, move_conj, p.left _ hu]
  · rw [normal_conj]
    rintro _ ⟨u,hu,rfl⟩
    change A.move _ (A.move _ (A.ρ k u)) = A.ρ k u
    rw [move_conj, move_conj, p.right _ hu]

omit [FiniteDimensional ℝ V] in
lemma Adjacent.across (p : A.Adjacent g h) : A.Adjacent g (g*h*g⁻¹) := by
  simpa only [mul_inv_cancel_right] using p.conj g

omit [FiniteDimensional ℝ V] in
lemma Adjacent.across_move (p : A.Adjacent g h) (hx : x ∈ A.normal g) :
    A.move (g*h*g⁻¹) x = x - A.move h x := by
  have e := A.move_conj g h x
  rw [p.src.minus hx, map_neg] at e
  have d := p.left _ hx
  rw [move_apply] at d
  rw [← neg_inj, e, neg_sub, eq_sub_iff_add_eq, add_comm]
  exact (sub_eq_iff_eq_add.mp d).symm

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ] {f : V →ₗ[ℝ] ℝ}

lemma Test.adjacent (t : A.Test g f) (ht : A.hasThird) (hh : A.Mirror h)
    (hy : y ∈ A.normal h) (hn : f y ≠ 0) : A.Adjacent g h := by
  have sg := involutions ht t.mirror
  have sh := involutions ht hh
  rcases t.mirror.alternatives hh with he | hp | ⟨a,p⟩
  · rw [← he] at hy
    exact (hn (t.zero y hy)).elim
  · exact (hn (t.perp _ hh hp y hy)).elim
  · rcases p.involutions sg sh with rfl | rfl | rfl
    · exact p.adjacent sg sh
    · exact (hn (t.half p sh hy)).elim
    · exact (hn (t.three_quarters p sg sh hy)).elim

lemma Test.exists_adjacent (t : A.Test g f) (ht : A.hasThird) :
    ∃ h, A.Adjacent g h ∧ ∃ y ∈ A.normal h, f y ≠ 0 := by
  obtain ⟨a,_,_,v,hv,hn⟩ := t.pick t.mirror
  exact ⟨_, t.adjacent ht (t.mirror.conj a) hv hn, v, hv, hn⟩

end TruthMines.Results.SymplecticTorus.Action
