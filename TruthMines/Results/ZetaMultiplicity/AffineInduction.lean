module

public import TruthMines.Results.ZetaMultiplicity.CommutativeComplement
public import TruthMines.Results.ZetaMultiplicity.TranslationDegree

/-!
# An irreducible with translation invariants

A nonzero space of U-invariants contains a line stable under the
affine group B, since B/U is abelian. Inducing from that line bounds
the original degree by the index of B.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory Artin Subgroup
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

private theorem common_irred (A B : Artin ℂ G) (hp : 0 < A.pair B) :
    ∃ j : Irr ℂ G, 0 < A.mult j ∧ 0 < B.mult j := by
  by_contra! h
  rw [A.pair_decomp B _ (Finset.Subset.refl _)] at hp
  have he (j : Irr ℂ G) (_hj : j ∈ A.constituents) : A.mult j * B.mult j = 0 := by
    rcases Nat.eq_zero_or_pos (A.mult j) with hh|hh
    · simp [hh]
    rw [Nat.eq_zero_of_le_zero (h j hh),mul_zero]
  rw [Finset.sum_eq_zero he] at hp
  exact lt_irrefl _ hp

private theorem fixed_nonzero {H : Subgroup G} {A : Artin ℂ G}
    (h : 0 < (cosetRep H).pair A) :
    ∃ x : A.V, x ≠ 0 ∧ ∀ g ∈ H, A.ρ g x = x := by
  rw [cosetRep,pair_perm] at h
  let := Module.finrank_pos_iff.mp h
  obtain ⟨x,hx⟩ := exists_ne (0 : (A.restrict H).ρ.invariants)
  exact ⟨x.val,fun he => hx (Subtype.ext he),fun g hg => x.property ⟨g,hg⟩⟩

private theorem fixed_pos {H : Subgroup G} (A : Artin ℂ G) {x : A.V}
    (hn : x ≠ 0) (h : ∀ g ∈ H, A.ρ g x = x) :
    0 < (cosetRep H).pair A := by
  rw [cosetRep,pair_perm,Module.finrank_pos_iff]
  refine ⟨⟨⟨x,?_⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩
  exact fun g => h g.val g.property

theorem affine_degree {C U : Subgroup G} [IsMulCommutative C]
    (hn : C ≤ normalizer U) (i : Irr ℂ G)
    (hi : 0 < (cosetRep U).mult i) : i.rep.dim ≤ (U ⊔ C).index := by
  let B : Subgroup G := U ⊔ C
  have hu : U ≤ B := le_sup_left
  let N := U.subgroupOf B
  let : N.Normal := (normal_subgroupOf_iff_le_normalizer hu).mpr (sup_le U.le_normalizer hn)
  rw [mult,pair_comm] at hi
  obtain ⟨x,hx,he⟩ := fixed_nonzero hi
  have hv : 0 < (cosetRep N).pair (i.rep.restrict B) :=
    fixed_pos (x := x) _ hx (fun g hg => he g.val hg)
  obtain ⟨j,hj,hij⟩ := common_irred _ _ hv
  rw [mult,pair_comm] at hj
  obtain ⟨y,hy,hy'⟩ := fixed_nonzero hj
  have hk := j.irred.le_ker_of_fixed N hy hy'
  have hd : j.rep.dim = 1 := by
    refine j.irred.dim_of_rho_comm fun g t => ?_
    have he : g*t/(t*g) ∈ N := adjoin_commutes hn g t
    have hu := MonoidHom.mem_ker.mp (hk he)
    rw [div_eq_mul_inv,map_mul] at hu
    have hh := congrArg (fun w => w * j.rep.ρ (t*g)) hu
    simp only [mul_assoc,← map_mul,inv_mul_cancel,mul_one,one_mul] at hh
    exact show j.rep.ρ g * j.rep.ρ t = j.rep.ρ t * j.rep.ρ g by
      rw [← map_mul,← map_mul]; exact hh
  have ho : IsOpen (B : Set G) := isOpen_discrete _
  have hp : 0 < i.rep.pair (j.rep.fromOpen ho) := by
    rw [pair_fromOpen_right,pair_comm]
    exact hij
  simpa only [dim_fromOpen,hd,mul_one] using i.irred.dim_le_of_pair_pos hp

end TruthMines.ZetaMultiplicity
