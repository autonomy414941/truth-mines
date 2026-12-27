module

public import TruthMines.Results.SymplecticTorus.NormalLattice
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


section

omit [FiniteDimensional ℝ V]

lemma same_sector (he : A.same g x y) : A.sector g x ↔ A.sector g y := by
  obtain ⟨l,hl,he⟩ := he
  have hd : (A.act g x - x) - (A.act g y - y) ∈ Λ := by
    have hi : A.ρ g (x - y - l) = x - y - l := mem_perp_iff.mp (mem_perp_move.mpr he)
    rw [map_sub,map_sub] at hi
    have e : A.ρ g x - A.ρ g y = x-y-l + A.ρ g l := sub_eq_iff_eq_add.mp hi
    rw [show A.act g x - x - (A.act g y - y) = A.ρ g x - A.ρ g y - (x-y) by
      unfold act; abel, e]
    convert Λ.sub_mem (A.integral g _ hl) hl using 1
    abel
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨h,by simpa only [sub_sub_cancel] using Λ.sub_mem hx hd⟩
  · rintro ⟨h,hy⟩
    exact ⟨h,by simpa only [sub_add_cancel] using Λ.add_mem hd hy⟩

lemma sector_equiv (A : Action G V Λ) (g h : G) (x : V) :
    A.sector (h*g*h⁻¹) (A.act h x) ↔ A.sector g x := by
  refine ⟨fun he => ?_,fun he => sector_conj he h⟩
  have e := sector_conj he h⁻¹
  rw [show h⁻¹*(h*g*h⁻¹)*h⁻¹⁻¹ = g by group] at e
  have hl : A.act h⁻¹ (A.act h x) - x ∈ Λ := by
    have h₁ := A.act_mul_sub h⁻¹ h x
    rw [inv_mul_cancel] at h₁
    have h₂ : A.act 1 x - x ∈ Λ := by simpa [act] using A.cocycle 1 1
    simpa only [sub_add_sub_cancel] using Λ.add_mem h₁ h₂
  exact (same_sector ⟨_,hl,by rw [sub_self,map_zero]⟩).mp e

lemma combine (A : Action G V Λ) (t : ℚ) (p : Λ [⋀^Fin 2]→ₗ[ℤ] ℚ)
    (hi : ∀ h (u : Fin 2 → Λ), p (fun i => A.onLattice h (u i)) = p u) :
    ∃ w : A.orbSecond, w.val.1 = p ∧ ∀ g x, A.sector g x → w.val.2 g x = t := by
  classical
  let c (g : G) (x : V) : ℚ := if A.sector g x then t else 0
  have hc : (p,c) ∈ A.orbSecond := by
    refine ⟨hi, fun g x he => ite_eq_right he, ?_, ?_⟩
    · intro g x y he
      simp only [c, same_sector he]
    · intro g h x
      simp only [c, A.sector_equiv g h x]
  exact ⟨⟨(p,c),hc⟩, rfl, fun _ _ he => ite_eq_left he⟩

end

variable [Fintype G]

def transfer (A : Action G V Λ) (g : G) (p : A.slice g [⋀^Fin 2]→ₗ[ℤ] ℚ) :
    Λ [⋀^Fin 2]→ₗ[ℤ] ℚ :=
  ∑ k : G, p.compLinearMap ((A.difference g).comp (A.linearPart k))

omit [FiniteDimensional ℝ V] in
lemma transfer_eval (A : Action G V Λ) (g : G) (p : A.slice g [⋀^Fin 2]→ₗ[ℤ] ℚ)
    (u : Fin 2 → Λ) : A.transfer g p u =
      ∑ k : G, p (fun i => A.difference g (A.linearPart k (u i))) := by
  let e : (Λ [⋀^Fin 2]→ₗ[ℤ] ℚ) →+ ℚ :=
    { toFun := fun w => w u
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum e (fun k => p.compLinearMap ((A.difference g).comp (A.linearPart k))) Finset.univ

omit [FiniteDimensional ℝ V] in
lemma transfer_invariant (A : Action G V Λ) (g : G) (p : A.slice g [⋀^Fin 2]→ₗ[ℤ] ℚ)
    (h : G) (u : Fin 2 → Λ) : A.transfer g p (fun i => A.onLattice h (u i)) = A.transfer g p u := by
  simp only [transfer_eval,linearPart_mul]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun k => p (fun i => A.difference g (A.linearPart k (u i))))

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- The restriction of any transferred alternating form to the normal
lattice is a positive rational multiple of the original form. -/
lemma transfer_factor (ht : A.hasThird) (hg : A.Mirror g) :
    ∃ c : ℚ, 0 < c ∧ ∀ (p : A.slice g [⋀^Fin 2]→ₗ[ℤ] ℚ) (u : Fin 2 → A.slice g),
      A.transfer g p (fun i => A.includeSlice g (u i)) = c * p u := by
  classical
  have hm (k : G) : ∃ m : ℤ, ∀ u : A.slice g,
      A.difference g (A.linearPart k (A.includeSlice g u)) = m • u := by
    obtain ⟨m,_,_,he⟩ := transport ht hg k
    exact ⟨m,fun u => Subtype.ext (Subtype.ext (he _ u.val.property))⟩
  choose m hm using hm
  have h₀ : m 1 ≠ 0 := by
    obtain ⟨b⟩ := hg.basis
    let u := b 0
    have h := hm 1 u
    intro e
    rw [e,zero_smul] at h
    have he : A.move g u.val = 0 := by
      have hh : A.move g (A.ρ 1 u.val) = 0 := congrArg (fun v : A.slice g => v.val.val) h
      rwa [rho_one] at hh
    exact move_ne_zero u.val.property (fun he => b.ne_zero 0 (Subtype.ext (Subtype.ext he))) he
  refine ⟨∑ k : G, (m k : ℚ)^2, ?_, ?_⟩
  · exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨1,Finset.mem_univ _,sq_pos_of_ne_zero (by
      exact_mod_cast h₀)⟩
  · intro p u
    rw [transfer_eval,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hm]
    rw [p.map_smul_univ (fun _ => m k) u]
    simp [zsmul_eq_mul]

lemma extend_form (ht : A.hasThird) (hx : A.sector g x)
    (p : A.slice g [⋀^Fin 2]→ₗ[ℤ] ℚ) (t : ℚ) :
    ∃ w : A.orbSecond, w.val.2 g x = t ∧
      ∀ u : Fin 2 → A.slice g, w.val.1 (fun i => A.includeSlice g (u i)) = p u := by
  obtain ⟨c,hc,he⟩ := transfer_factor ht (show A.Mirror g from ⟨x,hx⟩)
  obtain ⟨w,hp,hs⟩ := A.combine t _ (A.transfer_invariant g (c⁻¹ • p))
  refine ⟨w, hs _ _ hx, ?_⟩
  intro u
  rw [hp, he, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc.ne']

end TruthMines.Results.SymplecticTorus.Action
