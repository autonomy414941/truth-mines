module

public import TruthMines.CliqueFreeFractional.SmallerClique
public import TruthMines.CliqueFreeFractional.Diagonal

/-!
# The triangle-free starting case
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.CliqueFreeFractional

universe u

variable {V : Type u}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}
variable {f : V → ℕ} {a c : ℝ} {m : ℕ}

open FractionalDP HighGirthDegeneracy

theorem Bound.induce (bound : Bound G f S d) (strict : Strict G f S) :
    Degenerate (G.induce (S : Set V)) d := by
  intro T ht
  obtain ⟨x,hx,maximal⟩ := T.exists_max_image (fun x => f x.val) ht
  refine ⟨x,hx, le_trans (card_le_card_of_injOn Subtype.val ?_
    (Set.injOn_of_injective Subtype.val_injective)) (bound x x.property)⟩
  intro y hy
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  exact mem_back.mpr ⟨y.property,e,lt_of_le_of_ne (maximal y hy)
    (strict y y.property x x.property (SimpleGraph.induce_adj.mp e).symm)⟩

theorem Avoids.induce (free : Avoids G S 3) : FanFree (G.induce (S : Set V)) 1 := by
  intro x B h R hr U hu r u edges
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #R by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #U by omega)
  have he : G.Adj i j := SimpleGraph.induce_adj.mp (edges hi hj)
  have sub : {x.val,i.val,j.val} ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨x.property,i.property,j.property⟩
  exact free _ sub (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨h i (hr hi),h j (hu hj),he⟩)

theorem Achieves.project (h : Achieves (G.induce (S : Set V)) univ (fun _ => p)) :
    Achieves G S (fun _ => p) := by
  obtain ⟨L,hL⟩ := h
  have good (I) (hi : Independent (G.induce (S : Set V)) univ I) :
      Independent G S (I.image Subtype.val) := by
    constructor
    · intro x hx
      obtain ⟨w,_,rfl⟩ := mem_image.mp hx
      exact w.property
    apply G.isIndepSet_iff.mpr
    intro x hx y hy ne e
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
    exact (G.induce (S : Set V)).isIndepSet_iff.mp hi.2 hi' hj'
      (fun he => ne (congrArg Subtype.val he)) e
  refine ⟨L.map _ good,fun x hx => ?_⟩
  let w : (S : Set V) := ⟨x,hx⟩
  apply (hL w (mem_univ _)).trans
  apply L.mono
  intro I _
  by_cases e : w ∈ I
  · have m : x ∈ I.image Subtype.val := mem_image_of_mem _ e
    change hit w I ≤ hit x (I.image Subtype.val)
    simp [hit,e,m]
  rw [hit,ite_eq_right e]
  exact hit_nn _ _

open Filter Real

/-- Apply the checked fractional DP bound with t=1 to a disjoint
union of identical copies of the given graph. -/
theorem triangle_free : Sublinear.{u} 3 := by
  intro a ha
  obtain ⟨k,thm⟩ := fractional_dp.{u,u} 1 (ε := 1) (by norm_num)
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,large⟩ := eventually_atTop.mp (lim.eventually (eventually_ge_atTop (5*a)))
  refine ⟨m+k+1,?_⟩
  intro d hd V G f S strict free bound
  obtain ⟨q,hq,all⟩ := thm d (by omega) (bound.induce strict) free.induce
  obtain ⟨I,hi,many⟩ := all q le_rfl (diagonal _ q)
  have dp : 0 < (d:ℝ) := by exact_mod_cast show 0 < d by omega
  have le : a / d ≤ log d / ((4+1)*d) := by
    rw [div_le_div_iff₀ dp (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (large d (by omega)) dp.le]
  exact Achieves.project (of_diagonal hq hi (fun x =>
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg q)).trans (many x)))

end TruthMines.CliqueFreeFractional
