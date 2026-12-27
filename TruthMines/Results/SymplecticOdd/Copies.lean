module

public import TruthMines.Results.SymplecticOdd.Block
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus
open SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V} {A : Action G V Λ} {r a b k : G} {x y d z : V}
  {W : Submodule ℝ V} {H : Subgroup G} {s : Finset G}

/-- Prescribe a motion and a displacement on each of the selected blocks.
The displacement is specified through its inner products. -/
structure Copies (A : Action G V Λ) (x : V) (W : Submodule ℝ V)
    (r : G) (d : V) (s : Finset G) (k : G) (z : V) : Prop where
  shift : step A x k z
  onBlock : ∀ a ∈ s, ∀ v ∈ W,
    A.ρ k (A.ρ a v) = A.ρ a (A.ρ r v) ∧ ⟪A.ρ a v,z⟫ = ⟪v,d⟫
  outside : ∀ a, (∀ b ∈ s, push A a W ≠ push A b W) → ∀ v ∈ W,
    A.ρ k (A.ρ a v) = A.ρ a v ∧ ⟪A.ρ a v,z⟫ = 0

lemma Copies.agree (c : Copies A x W r d s k z) (l : Local A H x W r d)
    (ha : a ∈ H) (hb : b ∈ H) (hs : b ∈ s) (he : push A a W = push A b W)
    (hy : y ∈ W) :
    A.ρ k (A.ρ a y) = A.ρ a (A.ρ r y) ∧ ⟪A.ρ a y,z⟫ = ⟪y,d⟫ := by
  have hc : b⁻¹*a ∈ steady A H W := ⟨H.mul_mem (H.inv_mem hb) ha,steady_of_eq he⟩
  have e₁ := c.onBlock b hs _ (steady_mem hc hy)
  have e₂ := l.fixed.2 (b⁻¹*a) hc
  rw [← rho_mul A b (b⁻¹*a),mul_inv_cancel_left,← rho_mul A r (b⁻¹*a),
      (l.central _ hc).eq,rho_mul A (b⁻¹*a) r,← rho_mul A b (b⁻¹*a),
      mul_inv_cancel_left] at e₁
  refine ⟨e₁.1,e₁.2.trans ?_⟩
  conv_lhs => rhs; rw [← e₂]
  rw [A.iso]

lemma Block.distinct (hb : Block A W) (he : push A a W ≠ push A b W)
    (hy : y ∈ W) : A.ρ a y ∈ (push A b W)ᗮ :=
  ((hb.cases a b).resolve_left he) (push_mem _ _ hy)

lemma Copies.extend [DecidableEq G] (c : Copies A x W r d s k z)
    (l : Local A H x W r d) (hw : Block A W) (ha : A.act a x - x ∈ Λ)
    (hn : ∀ b ∈ s, push A a W ≠ push A b W) :
    Copies A x W r d (insert a s) (k*(a*r*a⁻¹)) (z + A.ρ a d) := by
  have hd := l.fixed.1
  have e (v : V) : A.ρ (a*r*a⁻¹) (A.ρ a v) = A.ρ a (A.ρ r v) := by
    rw [← rho_mul,inv_mul_cancel_right,rho_mul]
  have f (b) (he : push A b W ≠ push A a W) (v) (hv : v ∈ W) :
      A.ρ (a*r*a⁻¹) (A.ρ b v) = A.ρ b v ∧ ⟪A.ρ b v,A.ρ a d⟫ = 0 := by
    have hp := hw.distinct he hv
    refine ⟨supported_off ?_ hp,(Submodule.mem_orthogonal' _ _).mp hp _ (push_mem _ _ hd)⟩
    rw [normal_conj]
    exact push_mono A a l.support
  refine ⟨?_,?_,?_⟩
  · have hh := c.shift.mul (l.shift.conj ha)
    rwa [(c.outside a hn _ hd).1] at hh
  · intro b hb v hv
    rw [rho_mul,inner_add_right]
    rcases Finset.mem_insert.mp hb with rfl|hb
    · rw [e,(c.outside _ hn _ (supported_mem l.support hv)).1,
        (c.outside _ hn _ hv).2,zero_add,A.iso]
      exact ⟨rfl,rfl⟩
    · have hf := f b (hn b hb).symm v hv
      rw [hf.1,hf.2,add_zero]
      exact c.onBlock b hb _ hv
  · intro b hb v hv
    have hf := f b (hb a (Finset.mem_insert_self _ _)) v hv
    rw [rho_mul,inner_add_right,hf.1,hf.2,add_zero]
    exact c.outside b (fun i hi => hb i (Finset.mem_insert_of_mem hi)) v hv

lemma Local.copies (l : Local A H x W r d) (hw : Block A W)
    (hx : ∀ a ∈ H, A.act a x - x ∈ Λ) (hs : ∀ a ∈ s, a ∈ H) :
    ∃ k z, Copies A x W r d s k z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,0,step_zero _ _,by simp,by intros; simp⟩
  | @insert a s _ ih =>
    have ha := hs a (Finset.mem_insert_self _ _)
    have hsub (i) (hi : i ∈ s) := hs i (Finset.mem_insert_of_mem hi)
    obtain ⟨k,z,c⟩ := ih hsub
    by_cases hn : ∀ b ∈ s, push A a W ≠ push A b W
    · exact ⟨_,_,c.extend l hw (hx a ha) hn⟩
    push Not at hn
    obtain ⟨b,hb,he⟩ := hn
    refine ⟨k,z,c.shift,?_,?_⟩
    · intro i hi y hy
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact c.agree l ha (hsub _ hb) hb he hy
      · exact c.onBlock _ hi _ hy
    · exact fun i hi => c.outside i (fun j hj => hi j (Finset.mem_insert_of_mem hj))

end TruthMines.Results.SymplecticOdd
