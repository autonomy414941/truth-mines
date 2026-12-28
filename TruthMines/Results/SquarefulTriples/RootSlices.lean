module

public import TruthMines.Results.SquarefulTriples.LocalDensities

/-!
# Splitting the unrestricted count by the roots and the two charts
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form

instance (f : Form) : Finite (Roots f) := by
  have : NeZero f.a := ⟨f.ha.ne'⟩
  have : NeZero f.b := ⟨f.hb.ne'⟩
  have : NeZero f.c := ⟨f.hc.ne'⟩
  apply Finite.of_injective (fun t : Roots f => (t.a,t.b,t.c))
  intro s t he
  rw [Prod.mk.injEq,Prod.mk.injEq] at he
  exact Roots.ext he.1 he.2.1 he.2.2

namespace Slope

variable {f : Form} (h : f.Coprime)

def chartIndex (a : Slope f) := (a.roots,a.chart)

lemma slice_domain (s : Roots f.cube) (b : Bool) (X : ℝ) :
    (slice (all h X) chartIndex (s,b)).ncard = (domain h s b X).ncard := by
  refine Set.ncard_congr (fun a _ => a.w) ?_ ?_ ?_
  · rintro ⟨t,c,w⟩ ⟨hw,he⟩
    change (t,c) = (s,b) at he
    cases he
    exact hw
  · intro a d ha hd he
    have hj : (a.roots,a.chart) = (d.roots,d.chart) := ha.2.trans hd.2.symm
    exact Slope.ext (congrArg Prod.fst hj) (congrArg Prod.snd hj) he
  · intro w hw
    exact ⟨⟨s,b,w⟩,⟨hw,rfl⟩,rfl⟩

lemma all_sum [Fintype (Roots f.cube)] (n : ℕ) :
    ((all h n).ncard : ℝ)/(n:ℝ)^2 = ∑ s : Roots f.cube,
      (((domain h s false n).ncard : ℝ)/(n:ℝ)^2 + ((domain h s true n).ncard : ℝ)/(n:ℝ)^2) := by
  have hf := (all_count h (Nat.cast_nonneg (α := ℝ) n)).1
  have he := (sum_slices (S := all h n) (g := chartIndex)
    (fun a _ => mem_univ (chartIndex a)) (fun _ _ => hf.subset (fun _ ha => ha.1))).2
  rw [he,Fintype.sum_prod_type,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_bool,slice_domain,Nat.cast_add,add_div]
  ring

end Slope
end SquarefulTriples.Form
