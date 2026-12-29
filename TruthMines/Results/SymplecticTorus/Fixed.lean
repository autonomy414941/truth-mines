module

public import TruthMines.Results.SymplecticTorus.Triple
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


/-- A nonzero tangent vector fixed by the full centralizer. -/
structure FixedVector (A : Action G V Λ) (g : G) (v : V) : Prop where
  mirror : A.Mirror g
  ne : v ≠ 0
  fixed : ∀ k, Commute k g → A.ρ k v = v

variable {v : V}

omit [FiniteDimensional ℝ V] in
lemma FixedVector.self (hv : A.FixedVector g v) : A.ρ g v = v := hv.fixed g (Commute.refl g)

omit [FiniteDimensional ℝ V] in
lemma FixedVector.conj (hv : A.FixedVector g v) (a : G) :
    A.FixedVector (a*g*a⁻¹) (A.ρ a v) := by
  refine ⟨hv.mirror.conj a, (A.ρ a).map_ne_zero_iff.mpr hv.ne, ?_⟩
  intro k hc
  have e : Commute (a⁻¹*k*a) g := by
    change a⁻¹*k*a*g = g*(a⁻¹*k*a)
    calc
      _ = a⁻¹*(k*(a*g*a⁻¹))*a := by group
      _ = _ := by rw [hc.eq]; group
  have eh := congrArg (A.ρ a) (hv.fixed _ e)
  simpa only [rho_mul,rho_apply_inv] using eh

omit [FiniteDimensional ℝ V] in
lemma FixedVector.some_move (hv : A.FixedVector g v) :
    ∃ h, A.Mirror h ∧ A.move h v ≠ 0 := by
  by_contra! h
  apply hv.ne
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine hv.mirror.on_orbit (P := fun x => ⟪x,v⟫ = 0) ?_ (inner_zero_left v)
    (fun u w hu hw => by rw [inner_add_left,hu,hw,add_zero]) v
  intro a x hx
  exact (Submodule.mem_orthogonal _ _).mp (mem_perp_move.mpr (h _ (hv.mirror.conj a))) _ hx

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Positive degree three gives a sector one-form even when the input
comes from an untwisted alternating cube. -/
lemma fixed_vector (ht : A.hasThird) (hg : A.Mirror g) : ∃ v, A.FixedVector g v := by
  have hc := (rigidity ht hg).2.1
  have ht₀ := ht
  rcases ht with ⟨w,hn,hs,hy,hi⟩ | ⟨k,x,v,hx,hn,_,hk⟩
  · have hw : A.ThreeForm w := ⟨hn,hs,hy,hi⟩
    obtain ⟨z,_,_,hf,hc'⟩ := hw.nonzero_contract ht₀ hg
    let f := A.contract w z
    let v := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap f)
    have e (u : V) : ⟪v,u⟫ = f u := InnerProductSpace.toDual_symm_apply
    refine ⟨v,hg,?_,?_⟩
    · intro he
      apply hf
      ext u
      rw [← e, he, inner_zero_left,LinearMap.zero_apply]
    · intro a ha
      apply ext_inner_right ℝ
      intro u
      rw [inner_rho, e, e, hc' a⁻¹ ha.inv_left hc]
  · obtain ⟨a,ha⟩ := (rigidity ht₀ ⟨x,hx⟩).2.2 g hg
    have hconn : A.ConnectedFixed k := hc.transport ha
    have hv : A.FixedVector k v := ⟨⟨x,hx⟩,hn,fun b hb => hk b hb (same_of_connected hx hb hconn)⟩
    exact ⟨_, ha ▸ hv.conj a⟩

lemma FixedVector.adjacent (hv : A.FixedVector g v) (ht : A.hasThird)
    (hh : A.Mirror h) (hn : A.move h v ≠ 0) : A.Adjacent g h := by
  let f : V →ₗ[ℝ] ℝ :=
    { toFun := fun w => ⟪w,v⟫
      map_add' := fun w u => inner_add_left w u v
      map_smul' := fun c w => real_inner_smul_left w v c }
  have cent (k : G) (hc : Commute k g) (u : V) : f (A.ρ k u) = f u := by
    change ⟪A.ρ k u, v⟫ = ⟪u,v⟫
    rw [inner_rho,hv.fixed _ hc.inv_left]
  have t : A.Test g f := by
    refine ⟨hv.mirror,?_,?_,?_,fun k hk _ _ => cent k hk⟩
    · intro hz
      exact hv.ne ((inner_self_eq_zero (𝕜 := ℝ)).mp (show f v = 0 from by rw [hz]; rfl))
    · exact (Submodule.mem_orthogonal _ _).mp (mem_perp_iff.mpr hv.self)
    · rintro k _ hp _ ⟨u,rfl⟩
      rw [move_apply, map_sub, cent _ (commute_of_perp hp), sub_self]
  by_contra ne
  exact hn (mem_perp_move.mp ((Submodule.mem_orthogonal _ _).mpr
    (fun y hy => Classical.byContradiction fun he => ne (t.adjacent ht hh hy he))))

end TruthMines.Results.SymplecticTorus.Action
