module

public import TruthMines.Results.SymplecticTorus.Meeting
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


variable {k : G} {v : V}

lemma Mirror.extend_sign (hg : A.Mirror g) (hx : x ∈ A.normal g) (hn : x ≠ 0)
    (e : A.ρ k x = x ∨ A.ρ k x = -x) :
    (∀ u ∈ A.normal g, A.ρ k u = u) ∨ (∀ u ∈ A.normal g, A.ρ k u = -u) := by
  rcases e with he | he
  · left
    intro u hu
    simpa only [one_smul,LinearEquiv.coe_coe] using hg.extend hx hn (A.ρ k).toLinearMap
      (fun _ => (A.commI k _).symm) (fun _ => (A.commJ k _).symm)
      (r := 1) (by rw [one_smul]; exact he) hu
  · right
    intro u hu
    simpa only [neg_one_smul,LinearEquiv.coe_coe] using hg.extend hx hn (A.ρ k).toLinearMap
      (fun _ => (A.commI k _).symm) (fun _ => (A.commJ k _).symm)
      (r := -1) (by rw [neg_one_smul]; exact he) hu

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma FixedVector.central_sign (hv : A.FixedVector g v) (ht : A.hasThird)
    (hk : Commute k g) :
    (∀ u ∈ A.normal g, A.ρ k u = u) ∨ (∀ u ∈ A.normal g, A.ρ k u = -u) := by
  obtain ⟨h,hh,hn⟩ := hv.some_move
  have p := hv.adjacent ht hh hn
  have q := p.conj k
  have hc : k*g*k⁻¹ = g := by rw [hk.eq, mul_inv_cancel_right]
  rw [hc] at q
  have he := hv.sign ht p q hn
  have hn' : A.move g (A.move h v) ≠ 0 := by
    intro e
    exact hn (by rw [← p.right _ (A.move_mem h v),e,map_zero])
  apply hv.mirror.extend_sign (A.move_mem g (A.move h v)) hn'
  rw [← move_conj, hc, ← move_conj, hv.fixed _ hk]
  exact he

lemma FixedVector.along (hv : A.FixedVector g v) (ht : A.hasThird)
    (p : A.Adjacent g h) (e : k*g*k⁻¹ = h) :
    (∀ u ∈ A.normal g, A.move g (A.ρ k u) = -u) ∨
    (∀ u ∈ A.normal g, A.move g (A.ρ k u) = u) := by
  have hc : Commute ((g*h)⁻¹*k) g := by
    change (g*h)⁻¹*k*g = g*((g*h)⁻¹*k)
    calc
      _ = (g*h)⁻¹*(k*g*k⁻¹)*k := by group
      _ = (g*h)⁻¹*((g*h)*g*(g*h)⁻¹)*k := by rw [e,p.conjugate]
      _ = _ := by group
  have he (u : V) : A.ρ k u = A.ρ (g*h) (A.ρ ((g*h)⁻¹*k) u) := by
    rw [← rho_mul,mul_inv_cancel_left]
  rcases hv.central_sign ht hc with H | H
  · left
    intro u hu
    rw [he, H u hu,p.transport hu,map_neg, p.left u hu]
  · right
    intro u hu
    rw [he,H u hu,map_neg,p.transport hu,neg_neg,p.left u hu]

/-- Every return from the group orbit to a normal line is scalar, with
the scalars of the doubled orthogonal projection integral. -/
theorem transport (ht : A.hasThird) (hg : A.Mirror g) (k : G) :
    ∃ m : ℤ, -2 ≤ m ∧ m ≤ 2 ∧ ∀ u ∈ A.normal g, A.move g (A.ρ k u) = m • u := by
  obtain ⟨v,hv⟩ := fixed_vector ht hg
  have hs := involutions ht hg
  rcases hg.alternatives (hg.conj k) with e | hp | ⟨a,p⟩
  · have hc : Commute k g := by
      have he : k*g*k⁻¹ = g := hs.eq_of_maps hs fun u hu => by
        rw [e, normal_conj]
        exact ⟨u,hu,rfl⟩
      change k*g = g*k
      rw [← inv_mul_cancel_right (k*g) k,he]
    rcases hv.central_sign ht hc with H | H
    · refine ⟨2,by decide,by decide,?_⟩
      intro u hu
      rw [H _ hu, hs.double hu, ← Int.cast_smul_eq_zsmul ℝ]
      norm_num
    · refine ⟨-2,by decide,by decide,?_⟩
      intro u hu
      rw [H _ hu,map_neg, hs.double hu, ← Int.cast_smul_eq_zsmul ℝ]
      norm_num
  · refine ⟨0,by decide,by decide,?_⟩
    intro u hu
    rw [zero_smul]
    apply mem_perp_move.mp
    apply hp
    rw [normal_conj]
    exact ⟨u,hu,rfl⟩
  · rcases hv.along ht (hv.meeting ht p (hg.conj k)) (k := k) rfl with H | H
    · exact ⟨-1,by decide,by decide,fun u hu => by rw [H _ hu,neg_one_smul]⟩
    · exact ⟨1,by decide,by decide,fun u hu => by rw [H _ hu,one_smul]⟩

end TruthMines.Results.SymplecticTorus.Action
