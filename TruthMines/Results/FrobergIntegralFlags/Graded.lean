module

public import TruthMines.Results.FrobergIntegralFlags.Statement
public import TruthMines.Core.Algebra.ArtinianMinorEngine.GradedHilbert

@[expose] public section

/-!
# Growth along a flag of homogeneous ideals

Uses the shared dimension-generic homogeneous pieces and Macaulay maps.
The key bound here is `hilbert_step`. For every prefix, the drop in degree
`j` is at most the dimension *after* division by that prefix in degree `j-d`.
This accounts for relations of all orders without constructing a resolution.
-/

namespace TruthMines.Results.FrobergIntegralFlags

open TruthMines.Core.Algebra.ArtinianMinorEngine MvPolynomial Module

noncomputable section

variable {n d : ℕ} {K : Type*} [Field K]

/-- The subspace added by a map is at most as large as its source modulo
any subspace that maps into the old target. The graph over that subspace
embeds into the kernel of the sum map. -/
private theorem quotient_step {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [Module.Finite K V] [Module.Finite K W]
    (S : Submodule K V) (I J : Submodule K W) (f : V →ₗ[K] W)
    (hf : ∀ x ∈ S, f x ∈ I) (hJ : J ≤ LinearMap.range (I.subtype.coprod f)) :
    finrank K (W ⧸ I) ≤ finrank K (W ⧸ J) + finrank K (V ⧸ S) := by
  let L := I.subtype.coprod f
  let g : S →ₗ[K] I := (f.comp S.subtype).codRestrict I fun x => hf _ x.2
  let graph : S →ₗ[K] LinearMap.ker L :=
    ((-g).prod S.subtype).codRestrict (LinearMap.ker L) fun x => by
      rw [LinearMap.mem_ker]
      change -f (x : V) + f (x : V) = 0
      exact neg_add_cancel _
  have hinj : Function.Injective graph := fun x y h =>
    Subtype.ext (congrArg (fun z : LinearMap.ker L => z.val.2) h)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have hr : finrank K J ≤ finrank K (LinearMap.range L) := Submodule.finrank_mono hJ
  have he := L.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at he
  have hI := I.finrank_quotient_add_finrank
  have hJ' := J.finrank_quotient_add_finrank
  have hS := S.finrank_quotient_add_finrank
  omega

/-- Prefix of arbitrary length, including the empty prefix. -/
theorem hilbert_empty (hn : 0 < n) (F : ℕ → MvPolynomial (Fin n) K) (j : ℕ) :
    hilbert (takeForms F 0) j = dim n j := by
  have he : part (takeForms F 0) j = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p hp
    rw [mem_part, Ideal.mem_span_range_iff_exists_fun] at hp
    obtain ⟨c, hc⟩ := hp
    exact Subtype.ext (by simpa using hc.symm)
  have h := hilbert_add_finrank hn (takeForms F 0) j
  rw [he, finrank_bot, add_zero] at h
  exact h

/-- The exact-sequence inequality for adjoining a single generator. -/
theorem hilbert_step (F : ℕ → MvPolynomial (Fin n) K)
    (hF : ∀ i, (F i).IsHomogeneous d) (r : ℕ) {j : ℕ} (hj : d ≤ j) :
    hilbert (takeForms F r) j ≤
      hilbert (takeForms F (r + 1)) j + hilbert (takeForms F r) (j - d) := by
  let f : Piece n K (j - d) →ₗ[K] Piece n K j :=
    { toFun := fun g => ⟨g.val * F r, by
        rw [mem_homogeneousSubmodule]
        simpa [Nat.sub_add_cancel hj] using
          ((mem_homogeneousSubmodule _ _).mp g.2).mul (hF r)⟩
      map_add' := fun x y => Subtype.ext (add_mul x.val y.val _)
      map_smul' := fun a x => Subtype.ext (smul_mul_assoc a x.val _) }
  apply quotient_step (part (takeForms F r) (j-d)) (part (takeForms F r) j)
    (part (takeForms F (r+1)) j) f
  · intro x hx
    rw [mem_part] at hx ⊢
    exact Ideal.mul_mem_right _ _ hx
  · intro p hp
    rw [part_eq_range_macaulayMap (takeForms F (r + 1)) (fun i => hF i.val) j hj,
      LinearMap.mem_range] at hp
    obtain ⟨g, rfl⟩ := hp
    let a := macaulayMap (takeForms F r) (fun i => hF i.val) j hj (fun i => g i.castSucc)
    have ha : a ∈ part (takeForms F r) j := by
      rw [part_eq_range_macaulayMap (takeForms F r) (fun i => hF i.val) j hj]
      exact ⟨_, rfl⟩
    refine ⟨(⟨a, ha⟩, g (Fin.last r)), ?_⟩
    apply Subtype.ext
    exact (Fin.sum_univ_castSucc (fun i => (g i).val * F i.val)).symm

end
end TruthMines.Results.FrobergIntegralFlags
