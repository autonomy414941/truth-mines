module

public import TruthMines.Results.SymplecticTorus.Tests
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable {a : ℝ} {f : V →ₗ[ℝ] ℝ}

lemma Overlap.inv_right (p : A.Overlap g h a) : A.Overlap g h⁻¹ a := by
  refine ⟨p.pos,p.lt,?_,?_⟩ <;> rw [proj_eq_of_normal_eq (A.normal_inv h)]
  · exact p.left
  · rw [normal_inv]; exact p.right

lemma Overlap.move_inj (p : A.Overlap g h a) (hx : x ∈ A.normal h) (hy : y ∈ A.normal h)
    (he : A.move g x = A.move g y) : x = y := by
  have e : A.proj g (x-y) = 0 := by
    rw [proj_zero, mem_perp_move, map_sub, he, sub_self]
  have hp := p.right _ ((A.normal h).sub_mem hx hy)
  rw [e, map_zero] at hp
  exact sub_eq_zero.mp ((smul_eq_zero.mp hp.symm).resolve_left p.pos.ne')

lemma Overlap.test_move (p : A.Overlap g h a)
    (hf : ∀ u ∈ A.normal g, f (A.move h u) = 0) (hy : y ∈ A.normal h) :
    f y = 0 := by
  obtain ⟨v,rfl⟩ := hy
  have e := hf _ (A.proj_mem g (A.proj h v))
  rw [p.cross (A.proj_mem h v), move_proj, map_smul, smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left p.pos.ne'

lemma Overlap.cubic_norm (p : A.Overlap g h (1/3)) (hg : A.Scale g 3)
    (hh : A.Scale h 3) (hx : x ∈ A.normal g) :
    ⟪A.move g (A.move h x), A.move g (A.move h x)⟫ = ⟪x,x⟫ := by
  rw [hg.mul_proj, proj_norm p.right (A.move_mem h x), hh.mul_proj, proj_norm p.left hx]
  ring

omit [FiniteDimensional ℝ V] in
lemma commute_of_minus (he : ∀ u ∈ A.normal g, A.ρ h u = -u) : Commute h g := by
  apply A.faithful
  ext v
  have hv := he _ (A.move_mem g v)
  rw [move_apply,map_sub] at hv
  have hp : A.ρ h v + v ∈ (A.normal g)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    have h₁ := A.iso h u v
    rw [he _ hu, inner_neg_left] at h₁
    rw [inner_add_right]; linarith
  have hk := mem_perp_iff.mp hp
  rw [map_add] at hk
  rw [rho_mul, rho_mul]
  calc
    _ = A.ρ h v - (A.ρ h v - A.ρ h (A.ρ g v)) := by abel
    _ = (A.ρ h v + v) - A.ρ g v := by rw [hv]; abel
    _ = _ := by rw [← hk]; abel

lemma Overlap.cubic_fix_vector [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (p : A.Overlap g h (1/3)) (hg : A.Scale g 3) (hh : A.Scale h 3) :
    ∃ v ∈ A.normal g, v ≠ 0 ∧
      (A.move g (A.move h v) = v ∨ A.move g (A.move h⁻¹ v) = v) := by
  obtain ⟨v,hv,hv',hn,hm⟩ := hg.mirror.shortest
  refine ⟨v,hv',hn,?_⟩
  have he : A.move g (A.move h v) + A.move g (A.move h⁻¹ v) = A.move g v := by
    rw [← map_add, ← delta_apply, hh.delta, map_smul, p.symm.cross hv']
    module
  let u := A.move g (A.move h v)
  let w := A.move g (A.move h⁻¹ v)
  have hu : ⟪u,u⟫ = ⟪v,v⟫ := p.cubic_norm hg hh hv'
  have hw : ⟪w,w⟫ = ⟪v,v⟫ := p.inv_right.cubic_norm hg hh.inv hv'
  have hsum : ⟪u+w,v⟫ + ⟪v,u+w⟫ = 3 * ⟪v,v⟫ := by
    rw [show u + w = A.move g v from he]
    have h₁ := hg.norm_move hv'
    rw [move_apply, inner_sub_left, inner_sub_right, inner_sub_right, A.iso] at h₁
    rw [move_apply, inner_sub_left, inner_sub_right]
    linarith
  have half (z : V) (hz : z ∈ Λ) (hz' : z ∈ A.normal g) (he' : z ≠ v)
      (heq : ⟪z,z⟫ = ⟪v,v⟫) : ⟪z,v⟫ + ⟪v,z⟫ ≤ ⟪v,v⟫ := by
    have h₁ := hm _ (Λ.sub_mem hz hv) ((A.normal g).sub_mem hz' hv') (sub_ne_zero.mpr he')
    have h₂ : ⟪v,v⟫ ≤ ⟪z-v,z-v⟫ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h₁ _
    rw [inner_sub_left,inner_sub_right,inner_sub_right] at h₂
    linarith
  by_contra! hne
  have h₁ := half u (A.move_integral g (A.move_integral h hv)) (A.move_mem _ _) hne.1 hu
  have h₂ := half w (A.move_integral g (A.move_integral h⁻¹ hv)) (A.move_mem _ _) hne.2 hw
  rw [inner_add_left, inner_add_right] at hsum
  linarith [real_inner_self_pos.mpr hn]

lemma Mirror.full_fix (hg : A.Mirror g) (hv : x ∈ A.normal g) (hn : x ≠ 0)
    (he : A.move g (A.move h x) = x) :
    ∀ u ∈ A.normal g, A.move g (A.move h u) = u := by
  intro u hu
  have hi (v : V) : A.move g (A.move h (A.I v)) = A.I (A.move g (A.move h v)) := by
    simp only [move_apply, map_sub, A.commI]
  have hj (v : V) : A.move g (A.move h (A.J v)) = A.J (A.move g (A.move h v)) := by
    simp only [move_apply, map_sub, A.commJ]
  have h₁ := hg.extend hv hn ((A.move g).comp (A.move h)) hi hj
    (r := 1) (he.trans (one_smul ℝ _).symm) hu
  simpa only [LinearMap.comp_apply, one_smul] using h₁

/-- In coordinates `(x,y) ↦ x + (1-h)y` on the two-line span, the central
cube is the cube of the order-six two-by-two matrix times the order-three
action on the first line. -/
lemma Test.zero_cubic_pair (t : A.Test g f) (p : A.Overlap g h (1/3))
    (hg : A.Scale g 3) (hh : A.Scale h 3)
    (he : ∀ u ∈ A.normal g, A.move g (A.move h u) = u) (hy : y ∈ A.normal h) :
    f y = 0 := by
  let k := g * h⁻¹
  have h₁ (u : V) (hu : u ∈ A.normal g) :
      A.ρ h⁻¹ u = u + A.move h (A.ρ g u) := by
    have heq : A.move h (A.move g u) = A.delta h u := by
      apply p.move_inj (A.move_mem h _) (A.delta_mem h _)
      rw [he _ (A.move_mem g u), hh.delta, map_smul, p.symm.cross hu]
      module
    rw [delta_apply, move_apply A g, map_sub, move_apply A h⁻¹] at heq
    calc
      _ = u - ((A.move h u + (u - A.ρ h⁻¹ u)) - A.move h u) := by abel
      _ = _ := by rw [← heq]; abel
  have h₂ (u : V) (hu : u ∈ A.normal g) :
      A.ρ k u = A.move h (A.ρ g u) := by
    have heq := he _ (rho_self_mem hu)
    rw [move_apply A g] at heq
    dsimp [k]
    rw [rho_mul, h₁ u hu, map_add]
    exact (sub_eq_iff_eq_add.mp heq).symm
  have h₃ (u : V) (hu : u ∈ A.normal g) :
      A.ρ k (A.move h u) = A.move h (A.ρ g u) - A.ρ g u := by
    rw [move_apply A h u, map_sub, h₂ _ hu]
    simp only [k, rho_mul, rho_inv_apply]
  let c := k*k*k
  have hc (u : V) (hu : u ∈ A.normal g) : A.ρ c u = -u := by
    dsimp [c]
    rw [rho_mul, rho_mul, h₂ _ hu, h₃ _ (rho_self_mem hu), map_sub,
      h₃ _ (rho_self_mem (rho_self_mem hu)), h₂ _ (rho_self_mem (rho_self_mem hu)),
      hg.cube hu]
    abel
  have fix := t.minus c (commute_of_minus hc) (connected_of_pair he) hc
  apply p.test_move _ hy
  intro u hu
  have hk : A.ρ c (A.ρ k (A.ρ g⁻¹ u)) = -(A.ρ k (A.ρ g⁻¹ u)) := by
    rw [← rho_mul, show c*k = k*c by dsimp [c]; group, rho_mul,
        hc _ (rho_inv_mem hu), map_neg]
  rw [h₂ _ (rho_inv_mem hu), rho_apply_inv] at hk
  have h₄ := fix (A.move h u)
  rw [hk, map_neg] at h₄
  linarith

lemma Test.zero_third [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (t : A.Test g f) (p : A.Overlap g h (1/3)) (hg : A.Scale g 3) (hh : A.Scale h 3)
    (hy : y ∈ A.normal h) : f y = 0 := by
  obtain ⟨v,hv,hn,hv'|hv'⟩ := p.cubic_fix_vector hg hh
  · exact t.zero_cubic_pair p hg hh (hg.mirror.full_fix hv hn hv') hy
  · rw [← normal_inv A h] at hy
    exact t.zero_cubic_pair p.inv_right hg hh.inv (hg.mirror.full_fix hv hn hv') hy

lemma Test.zero_cubics [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (t : A.Test g f) (p : A.Overlap g h a) (hg : A.Scale g 3) (hh : A.Scale h 3)
    (hy : y ∈ A.normal h) : f y = 0 := by
  rcases p.cubics hg hh with ha | ha
  · subst a
    exact t.zero_third p hg hh hy
  subst a
  have pp := p.twist hg.mirror hh (by norm_num) (by norm_num)
  rw [show (1-3*(2/3)*(1-2/3) : ℝ) = 1/3 by norm_num] at pp
  apply p.test_move _ hy
  intro u hu
  have hv : A.ρ h u ∈ A.normal (h*g*h⁻¹) := by
    rw [normal_conj]
    exact ⟨u,hu,rfl⟩
  rw [move_apply, map_sub, t.zero _ hu, t.zero_third pp hg (hg.conj h) hv, sub_zero]

end TruthMines.Results.SymplecticTorus.Action
