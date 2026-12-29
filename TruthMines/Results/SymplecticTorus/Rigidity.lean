module

public import TruthMines.Results.SymplecticTorus.ThreeForm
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


variable {f : V →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
lemma sector_test (hx : A.sector g x) {v : V}
    (hn : v ≠ 0) (hv : A.ρ g v = v)
    (hk : ∀ h, Commute h g → A.same g (A.act h x) x → A.ρ h v = v) :
    ∃ f, A.Test g f ∧ A.Central g f := by
  let f : V →ₗ[ℝ] ℝ :=
    { toFun := fun w => ⟪w,v⟫
      map_add' := fun w u => inner_add_left w u v
      map_smul' := fun c w => real_inner_smul_left w v c }
  have he (k : G) (hc : Commute k g) (hs : A.same g (A.act k x) x) (u : V) :
      f (A.ρ k u) = f u := by
    change ⟪A.ρ k u, v⟫ = ⟪u,v⟫
    simpa only [hk k hc hs] using A.iso k u v
  have hcent : A.Central g f := fun k hc hconn =>
    he k hc (same_of_connected hx hc hconn)
  refine ⟨f, ⟨⟨x,hx⟩,?_,?_,?_,fun k hc hconn _ => hcent k hc hconn⟩, hcent⟩
  · intro hz
    exact hn ((inner_self_eq_zero (𝕜 := ℝ)).mp (show f v = 0 from by rw [hz]; rfl))
  · exact (Submodule.mem_orthogonal _ _).mp (mem_perp_iff.mpr hv)
  · rintro h hh hp _ ⟨u,rfl⟩
    rw [move_apply, map_sub, he h (commute_of_perp hp) (same_of_perp hh hp x), sub_self]

omit [FiniteDimensional ℝ V] in
lemma ConnectedFixed.transport {a : G} (hc : A.ConnectedFixed g)
    (he : a * h * a⁻¹ = g) : A.ConnectedFixed h := by
  subst g
  intro x y hx hy
  obtain ⟨v,hv,hn⟩ := hc _ _ (sector_conj hx a) (sector_conj hy a)
  refine ⟨A.ρ a⁻¹ v,A.integral a⁻¹ _ hv,?_⟩
  apply (A.ρ a).injective
  rw [map_zero, ← move_conj, map_sub, rho_apply_inv, ← act_sub, hn]

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma from_third (ht : A.hasThird) :
    (∀ g, A.Mirror g → ∃ f, A.Test g f) ∨ ∃ g f, A.Test g f ∧ A.Central g f := by
  rcases ht with ⟨w,hn,hs,hc,hi⟩ | ⟨g,x,v,hx,hn,hv,hk⟩
  · left
    exact fun _ => (show A.ThreeForm w from ⟨hn,hs,hc,hi⟩).test
  · right
    exact ⟨_,sector_test hx hn hv hk⟩

lemma no_cubic (ht : A.hasThird) (hh : A.Scale h 3) : False := by
  rcases from_third ht with htest | ⟨g,f,t,hc⟩
  · obtain ⟨_,t⟩ := htest h hh.mirror
    obtain ⟨k,_,hp,_,hy,hn⟩ := t.pick hh.mirror
    exact hn (t.zero_cubics hp hh (hh.conj k) hy)
  obtain ⟨k,_,hp,_,hy,hn⟩ := t.pick hh.mirror
  have ha := hh.conj k
  rcases t.mirror.scale_cases with hs | hs | hs | hs
  · exact hp.symm.not_cubic_six ha hs
  · exact hp.symm.not_cubic_four ha hs
  · exact hn (t.zero_cubics hp hs ha hy)
  · have he := hp.symm.cubic_invol ha hs.integral_two
    rw [he] at hp
    exact hn (hc.mixed hp hs ha hy)

lemma even_scales (ht : A.hasThird) (hg : A.Mirror g) : A.Scale g 2 ∨ A.Scale g 4 := by
  rcases hg.scale_cases with h | h | h | h
  · have hc := (h.sqr (by norm_num)).2
    norm_num at hc
    exact (no_cubic ht hc).elim
  · exact Or.inl h
  · exact (no_cubic ht h).elim
  · exact Or.inr h

lemma one_test (ht : A.hasThird) (hg : A.Mirror g) : ∃ k f, A.Test k f := by
  rcases from_third ht with htest | ⟨k,f,t,_⟩
  · exact ⟨g,htest g hg⟩
  · exact ⟨k,f,t⟩

lemma involutions (ht : A.hasThird) (hg : A.Mirror g) : A.Scale g 4 := by
  rcases even_scales ht hg with hs | hs
  · exfalso
    obtain ⟨k,f,t⟩ := one_test ht hg
    obtain ⟨a,b,hp,_,hy,hn⟩ := t.pick hg
    have hi : A.IntegralProj k 2 :=
      (even_scales ht t.mirror).elim Scale.integral Scale.integral_two
    have hh := hs.conj a
    have he := hp.symm.quartic hh hi
    obtain ⟨h₁,h₂⟩ := hh.sqr (by norm_num)
    rw [show (2 * (4 - 2) : ℝ) = 4 by norm_num] at h₂
    have h₃ : A.Overlap k (a*g*a⁻¹*(a*g*a⁻¹)) (1/2) := by
      refine t.mirror.overlap_of_eq h₂.mirror (by norm_num) (by norm_num) ?_
      rw [proj_eq_of_normal_eq h₁, ← he]
      exact hp.left
    exact hn (t.half h₃ h₂ (by rwa [h₁]))
  · exact hs

lemma Test.all_conj (t : A.Test g f) (ht : A.hasThird) (hh : A.Mirror h) :
    A.ConnectedFixed g ∧ ∃ a, a * g * a⁻¹ = h := by
  obtain ⟨k,a,p,_,hy,hn⟩ := t.pick hh
  have sg := involutions ht t.mirror
  have sh := (involutions ht hh).conj k
  rcases p.involutions sg sh with e | e | e
  · subst a
    obtain ⟨hconn,u,hu⟩ := p.quarter sg sh
    refine ⟨hconn,k⁻¹*u,?_⟩
    rw [show k⁻¹*u*g*(k⁻¹*u)⁻¹ = k⁻¹*(u*g*u⁻¹)*k by group,hu]
    group
  · subst a; exact (hn (t.half p sh hy)).elim
  · subst a; exact (hn (t.three_quarters p sg sh hy)).elim

theorem rigidity (ht : A.hasThird) (hg : A.Mirror g) :
    g*g = 1 ∧ A.ConnectedFixed g ∧ ∀ h, A.Mirror h → ∃ a, a*g*a⁻¹ = h := by
  obtain ⟨k,f,t⟩ := one_test ht hg
  obtain ⟨hc,a,ha⟩ := t.all_conj ht hg
  refine ⟨(involutions ht hg).invol, hc.transport (a := a⁻¹) ?_, ?_⟩
  · rw [← ha]; group
  · intro h hh
    obtain ⟨b,hb⟩ := (t.all_conj ht hh).2
    refine ⟨b*a⁻¹,?_⟩
    rw [← ha, ← hb]
    group

end TruthMines.Results.SymplecticTorus.Action
