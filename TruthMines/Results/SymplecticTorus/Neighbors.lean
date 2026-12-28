module

public import TruthMines.Results.SymplecticTorus.Circuit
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

lemma Overlap.composite (p : A.Overlap g h a) (hg : A.Scale g 4) (hh : A.Scale h 4)
    (hx : x ∈ A.normal g) : A.move g (A.move h x) = (4*a) • x := by
  rw [hh.two_proj, hg.two_proj, map_smul, p.left x hx]
  module

lemma Scale.adjacent_of_fixed (hg : A.Scale g 4) (hh : A.Scale h 4)
    (hx : x ∈ A.normal g) (hn : x ≠ 0) (he : A.move g (A.move h x) = x) :
    A.Adjacent g h := by
  have hp (y : V) (hy : y ∈ A.normal g) := hg.mirror.extend hx hn ((A.move g).comp (A.move h))
    (fun v => by simp only [LinearMap.comp_apply,move_I])
    (fun v => by simp only [LinearMap.comp_apply,move_J]) (r := 1) (by simpa using he) hy
  refine (hg.mirror.overlap_of_eq hh.mirror (a := 1/4) (by norm_num) (by norm_num) ?_).adjacent hg hh
  intro y hy
  have h₀ := hp y hy
  rw [LinearMap.comp_apply,hh.two_proj, hg.two_proj, map_smul, one_smul] at h₀
  calc
    _ = (1/4:ℝ) • (2:ℝ) • (2:ℝ) • A.proj g (A.proj h y) := by module
    _ = _ := by rw [h₀]

omit [FiniteDimensional ℝ V] in
lemma Adjacent.across_symm (p : A.Adjacent h (g*k*g⁻¹)) :
    g*g = 1 → A.Adjacent k (g*h*g⁻¹) := by
  intro he
  have ht := p.symm.conj g
  rw [show g*(g*k*g⁻¹)*g⁻¹ = (g*g)*k*(g*g)⁻¹ by group,he,one_mul,inv_one,mul_one] at ht
  exact ht

lemma Adjacent.transfer (p : A.Adjacent g h) (q : A.Adjacent g (h*k*h⁻¹)) :
    A.Adjacent k (g*h*g⁻¹) := by
  have e := q.conj h
  rw [p.braid,show h*(h*k*h⁻¹)*h⁻¹ = (h*h)*k*(h*h)⁻¹ by group,
    p.dst.invol,one_mul,inv_one,mul_one] at e
  exact e.symm

omit [FiniteDimensional ℝ V] in
lemma move_conjugate (A : Action G V Λ) (g h : G) (v : V) :
    A.move (g*h*g⁻¹) v = A.ρ g (A.move h (A.ρ g⁻¹ v)) := by
  rw [← move_conj,rho_apply_inv]

omit [FiniteDimensional ℝ V] in
lemma FixedVector.across (hv : A.FixedVector g v) (hg : A.Scale g 4) (h : G) :
    A.move g (A.move (g*h*g⁻¹) v) = -A.move g (A.move h v) := by
  rw [move_conjugate,hv.fixed _ (Commute.refl g).inv_left]
  have e := A.move_conj g g (A.move h v)
  rw [mul_inv_cancel_right] at e
  rw [e,hg.minus (A.move_mem _ _)]

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma FixedVector.return_move (hv : A.FixedVector g v) (ht : A.hasThird)
    (p : A.Adjacent g h) (q : A.Adjacent g k) (he : ¬ A.Adjacent k (g*h*g⁻¹)) :
    A.move k (A.move h v) = A.move k v := by
  have e : A.move (h*k*h⁻¹) v = 0 := by
    by_contra hn
    exact he (p.transfer (hv.adjacent ht (q.dst.mirror.conj h) hn))
  rw [move_conjugate,p.dst.inv_eq, map_eq_zero_iff _ (A.ρ h).injective] at e
  rw [move_apply A h, map_sub, e, sub_zero]

/-- Compare arbitrary neighbors by replacing one with its image across
the base line. If neither triangle were equilateral, the two return maps
would force adjacency already. -/
lemma FixedVector.sign (hv : A.FixedVector g v) (ht : A.hasThird)
    (p : A.Adjacent g h) (q : A.Adjacent g k) (hn : A.move h v ≠ 0) :
    A.move g (A.move k v) = A.move g (A.move h v) ∨
    A.move g (A.move k v) = -A.move g (A.move h v) := by
  by_cases he : A.Adjacent h (g*k*g⁻¹)
  · have e := hv.triangle p q.across he
    rw [hv.across p.src] at e
    exact e.elim (fun H => Or.inr (neg_eq_iff_eq_neg.mp H)) (fun H => Or.inl (neg_injective H))
  have he' : ¬ A.Adjacent k (g*h*g⁻¹) := fun e =>
    he (e.across_symm p.src.invol)
  have hm := hv.return_move ht p q he'
  have hm' := hv.return_move ht q p he
  exact hv.triangle p q (p.dst.adjacent_of_fixed q.dst (A.move_mem _ _) hn (by rw [hm,hm']))

lemma FixedVector.length (hv : A.FixedVector g v) (ht : A.hasThird)
    (hh : A.Mirror h) (hk : A.Mirror k) (hn : A.move h v ≠ 0) (hn' : A.move k v ≠ 0) :
    ⟪A.move k v,A.move k v⟫ = ⟪A.move h v,A.move h v⟫ := by
  have p := hv.adjacent ht hh hn
  have q := hv.adjacent ht hk hn'
  rw [← p.symm.norm (A.move_mem h v), ← q.symm.norm (A.move_mem k v)]
  rcases hv.sign ht p q hn with e | e
  · rw [e]
  · rw [e, inner_neg_left, inner_neg_right, neg_neg]

end TruthMines.Results.SymplecticTorus.Action
