module

public import TruthMines.Results.CycleLibrary.After

/-!
# The cycle color forced by each odd line
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : Queries S I R V} {s : Trials} {w : Keys} {g : Pt → Pt}
variable {a : Pt} {j u : Hue}

namespace Bundle
variable (B : Bundle univ x i) (hg : Varies g) (h : Wave (After e k g) x i s w)
include hg h

theorem reads (j : Hue) (hc : Color S (B.record ↑(univ : Finset Reader)) a u) :
    Reads (g ∘ pt a) u (e.line (B.holder a j)) (e.vertex (B.holder a j)).color := by
  intro d
  let p := B.holder a j
  have knows (l y) (hy : After (S := S) (I := I) (R := R) (V := V) e k g l y) :
      (launch y d).Bound k ∧ Observes (launch y d) {p} (fun _ => Prod.snd)
        (e.fineAt p d (g l)) := ⟨hy.1.lasts [] d,hy.2.alone hy.1 p d⟩
  exact B.isolate (t := fun l => e.fineAt p d (g l)) h (after_contrast e k hg) hc
    (fun y => launch y d) (fun _ _ _ he => by simp [launch,appendCode,he]) (fun _ => rfl) knows

theorem coherent : Coherent S (B.record ↑(univ : Finset Reader)) := by
  by_contra hn
  obtain ⟨a,y,hy⟩ := some_odd hg
  have all (u : Hue) : Color S (B.record ↑(univ : Finset Reader)) a u :=
    fun _ e c => (hn (c.sub e)).elim
  obtain ⟨_,_,_,e₁⟩ := (B.reads hg h 0 (all 0)).forced hy
  obtain ⟨_,_,_,e₂⟩ := (B.reads hg h 0 (all 1)).forced hy
  exact (by decide : (0 : Hue) ≠ 1) (e₁.trans e₂.symm)

theorem assignment (ha : OddLine g a) :
    ∃ r, Onto (g ∘ pt a) r ∧ ∀ j, e.line (B.holder a j) = some r ∧
      (B.vert (B.holder a j)).color = (e.requests r).color := by
  obtain ⟨y,hy⟩ := ha
  have fit (j) := (B.reads hg h j (color_of (B.entry a j) S)).forced hy
  obtain ⟨r,_,hr,_⟩ := fit 0
  refine ⟨r,hr,fun j => ?_⟩
  obtain ⟨v,hv,he,hc⟩ := fit j
  have er : v = r := he.unique hr
  subst v
  exact ⟨hv,hc.trans (congrArg Tag.color (e.vertex_of_line hv))⟩

theorem covers (b : Pt) :
    ∃ p, (B.vert p).color = (e.requests b).color := by
  have ex (a : Pt) : ∃ r, OddLine g a → Onto (g ∘ pt a) r ∧
      ∀ j, e.line (B.holder a j) = some r ∧ (B.vert (B.holder a j)).color = (e.requests r).color := by
    by_cases ha : OddLine g a
    · obtain ⟨r,hr⟩ := B.assignment hg h ha; exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose f hf using ex
  have inj (a r : Pt) (ha : OddLine g a) (hr : OddLine g r) (he : f a = f r) : a = r := by
    let L := B.perm.symm.trans e.role
    have ep : patch (copy r 0) = some a :=
      full_line (f := L) L.injective (fun j => ((hf a ha).2 j).1)
        (((hf r hr).2 0).1.trans (congrArg some he.symm))
    exact (Option.some.inj (ep.symm.trans (patch_copy r 0)))
  obtain ⟨a,ha,he⟩ := all_lines hg f (fun a h => (hf a h).1) inj b
  rw [←he]; exact ⟨_,((hf a ha).2 0).2⟩

theorem inferred (r : Pt) :
    ∃ t, t.Good S ∧ t.color = (e.requests r).color ∧
      (∃ j, B.vert j = t) ∧ (∀ j, (B.vert j).Adj t) ∧ ∀ j, (B.vert j).recover (e.requests r).color = t := by
  obtain ⟨q,hq⟩ := B.covers hg h r
  have hc := B.coherent hg h
  have all (p) : (B.role p,B.vert p) ∈ B.record ↑(univ : Finset Reader) := ⟨p,mem_univ _,rfl⟩
  have he (j) := hc.near _ _ _ _ (all j) (all q)
  refine ⟨_,hc.good _ _ (all q),hq,⟨q,rfl⟩,he,fun j => ?_⟩
  rw [←hq]
  exact Tag.get (hc.good _ _ (all _)) (hc.good _ _ (all _)) (he j)

end Bundle

end TruthMines.Results.CycleLibrary
