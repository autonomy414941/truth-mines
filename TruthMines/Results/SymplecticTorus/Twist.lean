module

public import TruthMines.Results.SymplecticTorus.Angles
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable {d e a : ℝ}

lemma proj_conj (A : Action G V Λ) (g h : G) (v : V) :
    A.proj (h*g*h⁻¹) v = A.ρ h (A.proj g (A.ρ h⁻¹ v)) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [normal_conj]
    exact ⟨_, A.proj_mem _ _, rfl⟩
  · apply mem_perp_iff.mpr
    have h₁ := mem_perp_iff.mp (A.proj_perp g (A.ρ h⁻¹ v))
    rw [rho_mul, rho_mul, map_sub, rho_inv_apply, h₁, map_sub, rho_apply_inv]

lemma proj_zero : A.proj g x = 0 ↔ x ∈ (A.normal g)ᗮ := by
  constructor
  · intro he
    simpa only [he,sub_zero] using A.proj_perp g x
  · intro hx
    apply Submodule.eq_starProjection_of_mem_orthogonal ((A.normal g).zero_mem)
    rwa [sub_zero]

lemma Overlap.cross (p : A.Overlap g h a) (hu : x ∈ A.normal h) :
    A.move h (A.proj g x) = a • A.move h x := by
  rw [← move_proj A h (A.proj g x), p.right x hu, map_smul]

lemma Overlap.conj_eq (p : A.Overlap g h a) (hh : A.Scale h e) (hx : x ∈ A.normal g) :
    A.proj g (A.proj (h*g*h⁻¹) x) = (1-e*a*(1-a)) • x := by
  have hm := A.move_mem h⁻¹ x
  rw [normal_inv] at hm
  have h₁ := p.cross hm
  have h₂ : A.proj g (A.delta h x) = (e*a) • x := by
    rw [hh.delta, map_smul, p.left x hx, mul_smul]
  have h₃ := h₂
  rw [delta_apply, map_add] at h₃
  have h₄ := congrArg (A.proj g) h₁
  rw [← delta_eq', map_smul, h₂] at h₄
  have h₅ (t : G) (v : V) : A.ρ t v = v - A.move t v := by rw [move_apply]; abel
  rw [proj_conj, h₅ h, h₅ h⁻¹]
  simp only [map_sub, proj_id hx, proj_id (A.proj_mem g _), h₄]
  calc
    _ = x - (A.proj g (A.move h x) + A.proj g (A.move h⁻¹ x)) + a • (e*a) • x := by abel
    _ = _ := by rw [h₃]; module

lemma Mirror.overlap_of_eq (hg : A.Mirror g) (hh : A.Mirror h)
    (ha : 0 < a) (hb : a < 1)
    (he : ∀ x ∈ A.normal g, A.proj g (A.proj h x) = a • x) : A.Overlap g h a := by
  obtain ⟨v,hv,hn⟩ := hg.exists_ne
  have ev := he v hv
  rcases hg.alternatives hh with eq | hp | ⟨b,hb'⟩
  · rw [proj_eq_of_normal_eq eq.symm, proj_id hv, proj_id hv] at ev
    exact (hb.ne ((smul_left_injective ℝ hn) (ev.symm.trans (one_smul ℝ v).symm))).elim
  · rw [proj_zero.mpr (hp (A.proj_mem _ _))] at ev
    exact (smul_ne_zero ha.ne' hn ev.symm).elim
  · have h : b = a := smul_left_injective ℝ hn ((hb'.left _ hv).symm.trans ev)
    exact h ▸ hb'

lemma Overlap.twist (p : A.Overlap g h a) (hg : A.Mirror g) (hh : A.Scale h e)
    (hb : 0 < 1-e*a*(1-a)) (hc : 1-e*a*(1-a) < 1) :
    A.Overlap g (h*g*h⁻¹) (1-e*a*(1-a)) :=
  hg.overlap_of_eq (hg.conj h) hb hc fun _ hx => p.conj_eq hh hx

lemma Overlap.quarter (p : A.Overlap g h (1/4)) (hg : A.Scale g 4) (hh : A.Scale h 4) :
    A.ConnectedFixed g ∧ ∃ w, w*g*w⁻¹ = h := by
  constructor
  · apply connected_of_pair (h := h)
    intro u hu
    rw [hh.two_proj, hg.two_proj, map_smul, p.left u hu]
    module
  · refine ⟨g*h, ?_⟩
    have he : A.normal (g*h*g*(g*h)⁻¹) = A.normal h := by
      apply Submodule.eq_of_le_of_finrank_eq _ ((hg.mirror.conj (g*h)).dim.trans hh.mirror.dim.symm)
      rw [normal_conj]
      rintro _ ⟨u,hu,rfl⟩
      change A.ρ (g*h) u ∈ A.normal h
      rw [rho_mul, hg.reflect, hh.reflect, map_sub, map_smul, proj_id hu, p.left u hu]
      convert (A.normal h).smul_mem (-2 : ℝ) (A.proj_mem h u) using 1
      module
    apply A.faithful
    ext v
    rw [(hg.conj (g*h)).reflect, hh.reflect, proj_eq_of_normal_eq he]

end TruthMines.Results.SymplecticTorus.Action
