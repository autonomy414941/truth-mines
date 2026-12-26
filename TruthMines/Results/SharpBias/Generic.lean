module

public import TruthMines.Results.SharpBias.Geometry
public import TruthMines.Results.SharpBias.Planes

/-! A transcendence-degree argument for complementary generic sections.
The two extra free scalars account for the two projective normalizations. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open AlgebraicIndependent Set
noncomputable section

variable {F K I J O P Q L M : Type} [Field F] [Field K] [Algebra F K]
variable [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

private theorem recover_column {e : I ≃ P ⊕ L} {a : L → P → K} {u : P → K}
    {p : P} (hu : u p ≠ 0) {S : Set K} (hx : range (rise e a u) ⊆ S)
    (ha : ∀ l i, i ≠ p → a l i ∈ S) (l : L) (i : P) :
    a l i ∈ (matroid F K).closure S := by
  let R := Algebra.adjoin F S
  have hc : S ⊆ R := Algebra.subset_adjoin
  have hu' : ∀ j, u j ∈ R := fun j => hc (hx ⟨e.symm (.inl j), by simp⟩)
  have he : a l i * u p ∈ R := by
    by_cases h : i = p
    · subst i
      have hh := hc (hx (mem_range_self (e.symm (.inr l))))
      rw [rise_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hh
      have hs : ∑ j ∈ Finset.univ.erase p, a l j • u j ∈ R :=
        sum_mem fun j hj => R.mul_mem (hc (ha l j (Finset.mem_erase.mp hj).1)) (hu' j)
      simpa using R.sub_mem hh hs
    · exact R.mul_mem (hc (ha l i h)) (hu' _)
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
  have h₁ : IsAlgebraic R (a l i * u p) := isAlgebraic_algebraMap (A := K) (⟨_, he⟩ : R)
  have h₂ : IsAlgebraic R (u p) := isAlgebraic_algebraMap (A := K) (⟨_, hu' p⟩ : R)
  simpa [mul_inv_cancel_right₀ hu] using h₁.mul (IsAlgebraic.inv_iff.mpr h₂)

private theorem param_count {p q l m r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hr : p + q = r + 1) :
    (l * (p-1) + m * (q-1)) + (p+l+(q+m)) < (l * p + (m * q + 2)) + r := by
  have hh : l * (p-1) + l = l * p := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  have hh' : m * (q-1) + m = m * q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
  omega

variable [Fintype I] [Fintype J] [Fintype L] [Fintype M]

theorem generic_planes {T : O → I → J → F} {r : ℕ} (h : GeomAtLeast T r)
    (e : I ≃ P ⊕ L) (f : J ≃ Q ⊕ M) (hr : Fintype.card P + Fintype.card Q = r+1) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : IsAlgClosed E)
      (a : L → P → E) (b : M → Q → E),
        Nonsingular (fun o => pull e f a b (liftTensor E T o)) := by
  classical
  obtain ⟨E, _, _, _, g, hg⟩ := free_points F ((L × P) ⊕ (M × Q) ⊕ Bool)
  let a := fun l i => g (.inl (l,i))
  let b := fun m j => g (.inr (.inl (m,j)))
  let c := g (.inr (.inr true))
  let d := g (.inr (.inr false))
  refine ⟨E, inferInstance, inferInstance, inferInstance, a, b, ?_⟩
  intro u v hz
  by_contra! hne
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hne.1
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hne.2
  change u p ≠ 0 at hp
  change v q ≠ 0 at hq
  let u' := (c / u p) • u
  let v' := (d / v q) • v
  have hu' : u' p = c := div_mul_cancel₀ _ hp
  have hv' : v' q = d := div_mul_cancel₀ _ hq
  let x := rise e a u'
  let y := rise f b v'
  let z : (L × {i // i ≠ p}) ⊕ (M × {j // j ≠ q}) → E :=
    Sum.elim (fun li => a li.1 li.2.val) (fun mj => b mj.1 mj.2.val)
  have hxy : ∀ o, pair (liftTensor E T o) x y = 0 := by
    intro o
    dsimp only [x,y,u',v']
    rw [rise_smul, rise_smul, pair_smul, ← pair_pull, hz, mul_zero]
  let S := (range x ∪ range y) ∪ range z
  have hx : range x ⊆ S := subset_union_left.trans subset_union_left
  have hy : range y ⊆ S := subset_union_right.trans subset_union_left
  have hs : range g ⊆ (matroid F E).closure S := by
    rw [range_subset_iff]
    rintro (⟨l,i⟩ | ⟨m,j⟩ | t)
    · apply recover_column (show u' p ≠ 0 by rw [hu']; exact hg.ne_zero _) hx _ l i
      exact fun l i hi => Or.inr ⟨.inl (l,⟨i,hi⟩),rfl⟩
    · apply recover_column (show v' q ≠ 0 by rw [hv']; exact hg.ne_zero _) hy _ m j
      exact fun m j hj => Or.inr ⟨.inr (m,⟨j,hj⟩),rfl⟩
    · apply (matroid F E).subset_closure S
      cases t
      · exact hy ⟨f.symm (.inl q), by unfold y; rw [rise_left]; exact hv'⟩
      · exact hx ⟨e.symm (.inl p), by unfold x; rw [rise_left]; exact hu'⟩
  have hcount := add_le_add_left (recover_size hg z hs) (↑r : ℕ∞)
  rw [add_right_comm] at hcount
  have hh := hcount.trans (add_le_add_left (h E x y hxy) _)
  rw [Fintype.card_congr e, Fintype.card_congr f] at hh
  have hpc : Fintype.card {i // i ≠ p} = Fintype.card P - 1 := by
    rw [Fintype.card_subtype_compl (· = p), Fintype.card_subtype_eq]
  have hqc : Fintype.card {j // j ≠ q} = Fintype.card Q - 1 := by
    rw [Fintype.card_subtype_compl (· = q), Fintype.card_subtype_eq]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hpc, hqc] at hh
  norm_cast at hh
  have hh' := param_count (l := Fintype.card L) (m := Fintype.card M)
    (Fintype.card_pos_iff.mpr ⟨p⟩) (Fintype.card_pos_iff.mpr ⟨q⟩) hr
  omega

end
end TruthMines.Results.SharpBias
