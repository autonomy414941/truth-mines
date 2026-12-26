module

public import TruthMines.Results.CliqueFreeFractional.Sampling
public import TruthMines.Results.FractionalDP.Solution

/-!
# Diagonal covers and ordinary fractional coloring
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

variable {V : Type*}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}

open FractionalDP

variable {q : ℕ}

def diagonal (G : SimpleGraph V) [Fintype V] (q : ℕ) : Cover G q (V × Fin q) where
  H := {
    Adj := fun i j => G.Adj i.1 j.1 ∧ i.2 = j.2
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun i e => G.loopless.irrefl i.1 e.1⟩ }
  host := Prod.fst
  size := by
    intro v
    conv_rhs => rw [← Fintype.card_fin q, ← card_univ]
    apply card_bij fun x _ => x.2
    · exact fun _ _ => mem_univ _
    · exact fun _ hx _ hy he => Prod.ext
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    exact fun i _ => ⟨(v,i), mem_filter.mpr ⟨mem_univ _,rfl⟩, rfl⟩
  project := fun e => e.1
  matching := fun e g h => Prod.ext h (e.2.symm.trans g.2)

variable [Fintype V]

local instance (priority := high) : DecidableEq (V × Fin q) :=
  fun a b => Classical.propDecidable (a = b)

/-- Draw a uniformly random layer of a diagonal cover. -/
theorem of_diagonal (hq : 0 < q) {I : Finset (V × Fin q)}
    (ind : (diagonal G q).H.IsIndepSet I)
    (many : ∀ x, (q : ℝ)*p ≤ #((diagonal G q).part x ∩ I)) :
    Achieves G univ (fun _ => p) := by
  let J (i : Fin q) : Finset V := univ.filter fun v => (v,i) ∈ I
  have good (i : Fin q) : Independent G univ (J i) := by
    refine ⟨subset_univ _,G.isIndepSet_iff.mpr ?_⟩
    intro v hv w hw ne e
    exact (diagonal G q).H.isIndepSet_iff.mp ind
      (show (v,i) ∈ I from (mem_filter.mp hv).2)
      (show (w,i) ∈ I from (mem_filter.mp hw).2)
      (by simp [ne]) ⟨e,rfl⟩
  have n : (univ : Finset (Fin q)).Nonempty :=
    ⟨⟨0,hq⟩,mem_univ _⟩
  refine ⟨Law.pool n (fun i _ => Law.point (J i) (good i)),fun x _ => ?_⟩
  have card : #((diagonal G q).part x ∩ I) = #(univ.filter fun i => x ∈ J i) := by
    apply card_bij fun w _ => w.2
    · rintro ⟨v,i⟩ hw
      obtain ⟨h,hi⟩ := mem_inter.mp hw
      have : v = x := (mem_filter.mp h).2
      subst v
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    · intro a ha b hb eq
      have ea : a.1 = x := (mem_filter.mp (mem_inter.mp ha).1).2
      have eb : b.1 = x := (mem_filter.mp (mem_inter.mp hb).1).2
      exact Prod.ext (ea.trans eb.symm) eq
    exact fun i hi => ⟨(x,i),mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,
      (mem_filter.mp (mem_filter.mp hi).2).2⟩,rfl⟩
  have le := many x
  rw [card] at le
  change p ≤ (∑ i ∈ (univ : Finset (Fin q)).attach, hit x (J i.1)) / ↑(#(univ : Finset (Fin q)))
  rw [sum_attach _ (fun i => hit x (J i)), card_univ,Fintype.card_fin,
    le_div_iff₀ (by positivity),mul_comm]
  unfold hit
  rw [sum_boole]
  exact le

end TruthMines.Results.CliqueFreeFractional
