module

public import TruthMines.Results.SymplecticTorus.Origin
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

open scoped Classical
variable {P : Type} {D : Blocks G P} {i j k : P}

lemma neutral (A : Action G V Λ) (x : V) : A.act 1 x - x ∈ Λ := by
  simpa [act] using A.cocycle 1 1

/-- Every swap of two vertices in a block is conjugate to a swap
through the chosen pivot, by another such swap. -/
lemma Blocks.all_swaps [DecidableEq P] {c : V}
    (h : ∀ i, ∃ a : G, D.σ a = Equiv.swap i (D.pivot i) ∧ A.act a c - c ∈ Λ)
    (hi : j ∈ D.block i) :
    ∃ a, D.σ a = Equiv.swap i j ∧ A.act a c - c ∈ Λ := by
  by_cases he : i = j
  · subst j
    exact ⟨1,by rw [map_one,Equiv.swap_self]; rfl,A.neutral c⟩
  by_cases hp : D.pivot i = j
  · rw [← hp]
    exact h i
  obtain ⟨a,ha,fa⟩ := h i
  obtain ⟨b,hb,fb⟩ := h j
  rw [Blocks.pivot_eq hi] at hb
  refine ⟨a*b*a⁻¹,?_,fixed_mul (fixed_mul fa fb) (fixed_inv fa)⟩
  rw [map_mul,map_mul,map_inv,ha,hb,Equiv.mul_swap_eq_swap_mul,mul_inv_cancel_right,
    Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (Ne.symm he) (Ne.symm hp),
    Equiv.swap_comm j i]

lemma KummerCoordinates.origin [DecidableEq P] (Q : KummerCoordinates A D)
    (h : ∀ i j, j ∈ D.block i → ∃ a x, D.σ a = Equiv.swap i j ∧ A.act a x - x ∈ Λ) :
    ∃ c, ∀ i j, j ∈ D.block i → ∃ a, D.σ a = Equiv.swap i j ∧ A.act a c - c ∈ Λ := by
  choose a x ha hx using fun i => h i _ (D.pivot_mem i)
  obtain ⟨c,hc⟩ := Q.prescribe x
  exact ⟨c,fun _ _ h => Blocks.all_swaps
    (fun i => ⟨a i,ha i,Q.shift_fixed (ha i) (hx i) (hc i)⟩) h⟩

variable [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  {p : V} [Fintype (A.Vertex p)]

lemma Seed.common (s : A.Seed g p) (ht : A.hasThird) :
    ∃ c, ∀ i j, j ∈ s.blocks.block i →
      ∃ a, s.blocks.σ a = Equiv.swap i j ∧ A.act a c - c ∈ Λ := by
  apply (s.chart ht).origin
  intro i j hij
  by_cases he : i = j
  · subst j
    exact ⟨1,0,by rw [map_one,Equiv.swap_self]; rfl,A.neutral 0⟩
  obtain ⟨a,ha⟩ := s.edge (s.link.mp hij) he
  obtain ⟨x,hx⟩ := s.mirror.conj a
  exact ⟨_,x,ha,hx.2⟩

lemma Seed.fixed (s : A.Seed g p) (ht : A.hasThird) {c : V}
    (h : ∀ i j, j ∈ s.blocks.block i →
      ∃ a, s.blocks.σ a = Equiv.swap i j ∧ A.act a c - c ∈ Λ)
    {h₀ : G} (hg : A.Mirror h₀) : A.act h₀ c - c ∈ Λ := by
  obtain ⟨a,rfl⟩ := (rigidity ht s.mirror).2.2 _ hg
  obtain ⟨b,hb,hc⟩ := h _ _ (s.blocks.permutes a _ _ s.origin_pair)
  have he : a*g*a⁻¹ = b := by
    apply (s.chart ht).faithful
    rw [map_mul,map_mul,map_inv,hb]
    change s.blocks.σ a * s.blocks.σ g * (s.blocks.σ a)⁻¹ =
      Equiv.swap (s.blocks.σ a (A.first p)) (s.blocks.σ a (A.permute p g (A.first p)))
    rw [s.ends,Equiv.mul_swap_eq_swap_mul,mul_inv_cancel_right]
  rw [he]
  exact hc

omit [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma diagonal_shift {c : V} (hc : ∀ h, A.Mirror h → A.act h c - c ∈ Λ)
    (hg : A.Mirror g) (a : G) : A.move g (A.act a c - c) ∈ Λ := by
  have hm := hg.conj a⁻¹
  have hf := hc _ hm
  obtain ⟨w,hw⟩ := hm
  have hx := (sector_conj (x := c) (g := a⁻¹*g*(a⁻¹)⁻¹) (A := A) ⟨hw.1,hf⟩ a).2
  rw [show a*(a⁻¹*g*(a⁻¹)⁻¹)*a⁻¹ = g by group] at hx
  rw [move_apply,← act_sub]
  convert Λ.sub_mem (hc _ hg) hx using 1
  abel

theorem Seed.kummer (s : A.Seed g p) (ht : A.hasThird) : A.kummer := by
  obtain ⟨c,hc⟩ := s.common ht
  refine ⟨A.Vertex p,inferInstance,⟨A.first p⟩,s.blocks,s.chart ht,c,?_,?_⟩
  · intro i j hij
    obtain ⟨a,ha,hc'⟩ := hc i j hij
    refine ⟨a,ha.trans ?_,hc'⟩
    congr 1
    exact Subsingleton.elim _ _
  intro a i j hij
  change A.row g i _ - A.row g j _ ∈ Λ
  by_cases he : i = j
  · rw [he,sub_self]
    exact Λ.zero_mem
  obtain ⟨b,hb⟩ := s.every_difference ht (s.link.mp hij) he
  rw [hb]
  have hh := diagonal_shift (fun _ => s.fixed ht hc) (s.mirror.conj b) a
  have e := A.integral b⁻¹ _ hh
  rwa [move_conjugate,rho_inv_apply] at e

variable [Finite G]

theorem kummer_of_mirror (ht : A.hasThird) (hg : A.Mirror g) : A.kummer := by
  obtain ⟨p,s⟩ := make_seed ht hg
  let : Finite (A.Vertex p) := Set.finite_range (fun a => A.ρ a p)
  let := Fintype.ofFinite (A.Vertex p)
  exact s.kummer ht

end TruthMines.Results.SymplecticTorus.Action
