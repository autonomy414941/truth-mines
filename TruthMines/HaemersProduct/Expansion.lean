module

public import TruthMines.HaemersProduct.Project
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith

/-! A dimension expansion inequality. A sum over the automorphisms
makes all three relevant dimensions constant, including the dimension
of the intersection, which can vary even when the other two do not. -/

@[expose] public noncomputable section

open scoped Classical
open Module Submodule Finset
namespace TruthMines.HaemersProduct
open MycielskiHaemers

variable {V : Type} {K E : Type*} [Field K] [Infinite K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  {G : SimpleGraph V} [Fintype V] [Nonempty V] {t : ℝ}

theorem uniform_expansion (ht : t ≤ bound G K) (X S : V → Submodule K E)
    {x s b : ℕ} (hx : ∀ v, finrank K (X v) = x)
    (hs : ∀ v, finrank K (S v) = s)
    (hb : ∀ v, finrank K ↥(X v ⊓ S v) = b)
    (hadj : ∀ {u v}, G.Adj u v → X v ≤ S u) :
    (t - 2) * (x - (b : ℝ)) ≤ s - (x : ℝ) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have bx : b ≤ x := (hb v).symm.le.trans ((finrank_mono inf_le_left).trans (hx v).le)
  have bs : b ≤ s := (hb v).symm.le.trans ((finrank_mono inf_le_right).trans (hs v).le)
  rcases bx.eq_or_lt with he | h
  · rw [he, sub_self, mul_zero]
    exact sub_nonneg.mpr (by exact_mod_cast he ▸ bs)
  obtain ⟨W, hw⟩ := slice_pair X S hx hs hb
  obtain ⟨R⟩ := project_rep (G := G) (fun v => X v ⊓ W) (fun v => S v ⊓ W) hw
    (fun e => inf_le_inf (hadj e) le_rfl)
  have hpos : 0 < Fintype.card (Fin (x - b)) := by rw [Fintype.card_fin]; omega
  have est := (le_div_iff₀ (by exact_mod_cast hpos : 0 < (Fintype.card (Fin (x - b)) : ℝ))).mp
    (ht.trans (R.bound_le hpos))
  rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_add, Nat.cast_sub h.le, Nat.cast_sub bs] at est
  linarith

theorem dim_pi {I L F : Type*} [Fintype I] [Field L] [AddCommGroup F] [Module L F]
    [FiniteDimensional L F] (P : I → Submodule L F) :
    finrank L ↥(Submodule.pi Set.univ P) = ∑ i, finrank L (P i) := by
  let e : (Submodule.pi Set.univ P) ≃ₗ[L] (∀ i, P i) := {
    toFun := fun x i => ⟨x.val i, mem_pi.mp x.property i (Set.mem_univ _)⟩
    invFun := fun y => ⟨fun i => (y i).val, mem_pi.mpr fun i _ => (y i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans (finrank_pi_fintype L)

def TransitiveOnVertices (G : SimpleGraph V) : Prop :=
  ∀ u v, ∃ σ : G ≃g G, σ u = v

variable [Fintype (G ≃g G)]

omit [Fintype V] [Nonempty V] in
theorem orbit_sum (h : TransitiveOnVertices G) (p : V → ℕ) (u v : V) :
    ∑ σ : G ≃g G, p (σ u) = ∑ σ : G ≃g G, p (σ v) := by
  obtain ⟨τ, hτ⟩ := h v u
  let e : (G ≃g G) ≃ (G ≃g G) := {
    toFun := fun σ => τ.trans σ
    invFun := fun σ => τ.symm.trans σ
    left_inv := fun σ => by ext w; exact congrArg σ (τ.apply_symm_apply w)
    right_inv := fun σ => by ext w; exact congrArg σ (τ.symm_apply_apply w) }
  conv_rhs => rw [← e.sum_comp (fun σ => p (σ v))]
  rw [← hτ]
  rfl

def excess {L F : Type*} [Field L] [AddCommGroup F] [Module L F] (t : ℝ)
    (X S : Submodule L F) : ℝ :=
  (t - 2) * (finrank L X - (finrank L ↥(X ⊓ S) : ℝ)) + finrank L X - finrank L S

theorem expansion (h : TransitiveOnVertices G) (ht : t ≤ bound G K)
    (X S : V → Submodule K E)
    (hadj : ∀ {u v}, G.Adj u v → X v ≤ S u) (w : V) :
    ∑ σ : G ≃g G, excess t (X (σ w)) (S (σ w)) ≤ 0 := by
  let U (P : V → Submodule K E) (i : V) :=
    Submodule.pi Set.univ (fun σ : G ≃g G => P (σ i))
  have hr (P : V → Submodule K E) (i : V) :
      finrank K (U P i) =
        ∑ σ : G ≃g G, finrank K (P (σ w)) :=
    (dim_pi _).trans (orbit_sum h (fun v => finrank K (P v)) i w)
  have hcap (i : V) : U X i ⊓ U S i = U (fun v => X v ⊓ S v) i := by
    ext z
    constructor
    · exact fun hz => mem_pi.mpr fun j hj => ⟨mem_pi.mp hz.1 j hj, mem_pi.mp hz.2 j hj⟩
    · exact fun hz => ⟨mem_pi.mpr fun j hj => (mem_pi.mp hz j hj).1,
        mem_pi.mpr fun j hj => (mem_pi.mp hz j hj).2⟩
  have est := uniform_expansion (b := ∑ σ : G ≃g G, finrank K ↥(X (σ w) ⊓ S (σ w)))
    ht (U X) (U S) (hr X) (hr S)
    (fun i => (congrArg (fun P : Submodule K _ =>
      finrank K P) (hcap i)).trans (hr (fun v => X v ⊓ S v) i))
    (fun {u v} e _ hz => mem_pi.mpr fun σ hσ =>
      hadj (σ.map_rel_iff.mpr e) (mem_pi.mp hz σ hσ))
  simp only [Nat.cast_sum] at est
  simp only [excess, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith

end TruthMines.HaemersProduct
