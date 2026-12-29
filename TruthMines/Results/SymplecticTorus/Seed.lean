module

public import TruthMines.Results.SymplecticTorus.Transport
import Mathlib.Tactic.Group
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

/-- A point whose orbit turns one given reflection into a transposition.
The stabilizer of the point moves its partner. -/
structure Seed (A : Action G V Λ) (g : G) (p : V) : Prop where
  mirror : A.Mirror g
  moved : A.ρ g p ≠ p
  two : ∀ k, A.ρ g (A.ρ k p) ≠ A.ρ k p → A.ρ k p = p ∨ A.ρ k p = A.ρ g p
  third : ∃ a, A.ρ a p = p ∧ A.ρ a (A.ρ g p) ≠ A.ρ g p

variable {k : G} {u v : V}

omit [FiniteDimensional ℝ V] in
lemma FixedVector.positive_end (hv : A.FixedVector g v) (q : A.Adjacent g k)
    (e : A.move g (A.move k v) = u) :
    A.ρ g (A.ρ k (v+u)) = A.ρ k (v+u) ∧ A.ρ k (v+u) = v+u - (2:ℝ) • A.move k v := by
  subst u
  have a := A.move_mem k v
  have b := A.move_mem g (A.move k v)
  have ht : A.ρ k (v + A.move g (A.move k v)) =
      v + A.move g (A.move k v) - (2:ℝ) • A.move k v := by
    rw [move_rho A k, map_add, q.right _ a, two_smul]
  refine ⟨?_,ht⟩
  rw [ht,map_sub,map_add,hv.self,q.src.minus b,map_smul,move_rho A g (A.move k v)]
  module

lemma Adjacent.fix_first (q : A.Adjacent g k) {p : V}
    (he : A.ρ g (A.ρ k p) = A.ρ k p) :
    ∃ a, a*g*a⁻¹ = k ∧ A.ρ a p = p := by
  refine ⟨k*(g*k),?_,?_⟩
  · rw [show k*(g*k)*g*(k*(g*k))⁻¹ = k*((g*k)*g*(g*k)⁻¹)*k⁻¹ by group,
      q.conjugate, mul_inv_cancel_right]
  · rw [rho_mul,rho_mul,he,← rho_mul,q.dst.invol,rho_one]

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma FixedVector.endpoint (hv : A.FixedVector g v) (ht : A.hasThird)
    (p : A.Adjacent g h) (hn : A.move h v ≠ 0) (hu : A.move g (A.move h v) = u)
    (hk : A.Mirror k) (he : A.ρ k (v+u) ≠ v+u) :
    ∃ a, a*g*a⁻¹ = k ∧ A.ρ a (v+u) = v+u := by
  rcases hv.mirror.alternatives hk with eq | hp | ⟨a,ha⟩
  · refine ⟨1,?_,A.rho_one _⟩
    exact p.src.eq_of_maps (involutions ht hk) fun w hw => by rw [rho_one,← eq]; exact hw
  · exfalso
    apply he
    have hc := commute_of_perp hp
    have e : A.normal g ≤ (A.normal k)ᗮ := by
      intro x hx
      exact (Submodule.mem_orthogonal' _ _).mpr fun y hy =>
        (Submodule.mem_orthogonal _ _).mp (hp hy) x hx
    subst u
    rw [map_add,hv.fixed _ hc,mem_perp_iff.mp (e (A.move_mem _ _))]
  · have q := hv.meeting ht ha hk
    rcases hv.sign ht p q hn with e | e
    · exact q.fix_first (hv.positive_end q (e.trans hu)).1
    · exfalso
      apply he
      have eq : u = -A.move g (A.move k v) := by rw [e,hu,neg_neg]
      apply mem_perp_iff.mp
      apply mem_perp_move.mpr
      rw [eq,map_add,map_neg,q.right _ (A.move_mem _ _),add_neg_cancel]

/-- The two possible signs for the projected displacement are precisely
the two ends of an edge. This supplies the permutation set without a
classification of root systems. -/
theorem make_seed (ht : A.hasThird) (hg : A.Mirror g) : ∃ p, A.Seed g p := by
  obtain ⟨v,hv⟩ := fixed_vector ht hg
  obtain ⟨h,hh,hn⟩ := hv.some_move
  have q := hv.adjacent ht hh hn
  let u := A.move g (A.move h v)
  have hu : u ∈ A.normal g := A.move_mem _ _
  have e : A.ρ g (v+u) = v + -u := by rw [map_add,hv.self,q.src.minus hu]
  have ne : A.ρ g (v+u) ≠ v+u := by
    intro h₁
    have hm := mem_perp_move.mp (mem_perp_iff.mpr h₁)
    rw [map_add,mem_perp_move.mp (mem_perp_iff.mpr hv.self),zero_add,q.src.double hu] at hm
    have h₂ : u = 0 := (smul_eq_zero.mp hm).resolve_left (by norm_num)
    exact hn (by unfold u at h₂; rw [← q.right _ (A.move_mem _ _),h₂,map_zero])
  refine ⟨v+u,hg,ne,?_,?_⟩
  · intro k hk
    have hm : A.ρ (k⁻¹*g*(k⁻¹)⁻¹) (v+u) ≠ v+u := by
      intro he
      apply hk
      apply (A.ρ k⁻¹).injective
      rw [rho_inv_apply]
      rwa [inv_inv,rho_mul,rho_mul] at he
    obtain ⟨a,ha,ha'⟩ := hv.endpoint ht q hn rfl (hg.conj k⁻¹) hm
    have hc : Commute (k*a) g := by
      have he : k*a*g*(k*a)⁻¹ = g := by
        rw [show k*a*g*(k*a)⁻¹ = k*(a*g*a⁻¹)*k⁻¹ by group,ha]
        group
      change k*a*g = g*(k*a)
      exact mul_inv_eq_iff_eq_mul.mp he
    have he : A.ρ k (v+u) = A.ρ (k*a) (v+u) := by rw [rho_mul,ha']
    rw [he,map_add,hv.fixed _ hc,e]
    exact (hv.central_sign ht hc).imp (fun h => by rw [h _ hu]) (fun h => by rw [h _ hu])
  · have hf : A.ρ g (A.ρ h (v+u)) = A.ρ h (v+u) := (hv.positive_end q rfl).1
    obtain ⟨a,ha,ha'⟩ := q.fix_first hf
    refine ⟨a,ha',?_⟩
    have eq : A.ρ a (A.ρ g (v+u)) = A.ρ h (v+u) := by
      have ht₁ := A.move_conj a g (v+u)
      rw [ha,ha',move_apply,move_apply,map_sub,ha'] at ht₁
      exact (sub_right_inj.mp ht₁).symm
    intro he
    rw [eq] at he
    rw [he] at hf
    exact ne ((A.ρ g).injective hf)


end TruthMines.Results.SymplecticTorus.Action
