module

public import TruthMines.Results.CycleLibrary.Return

/-!
# With the extra actor active, a common nonconstant observation is impossible
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V D : Type} {S : Set ℕ} {x y : Run Reader S I R V D} {i : I} {p q : Reader}
  {A : Finset Reader} {H : Pt → Run Reader S I R V D → Prop} {s : Trials} {k w : Keys}
  {m : ℕ}

namespace Bundle
variable (B : Bundle univ x i)

theorem injective : Injective B.role := fun _ _ e => B.inj (mem_univ _) (mem_univ _) e

def perm : Roles := Equiv.ofBijective B.role ⟨B.injective,Finite.surjective_of_injective B.injective⟩

def holder (a : Pt) (j : Hue) := B.perm.symm (copy a j)

theorem owned (a : Pt) (j : Hue) : B.role (B.holder a j) = copy a j := B.perm.apply_symm_apply _

theorem entry (a : Pt) (j : Hue) :
    (copy a j,B.vert (B.holder a j)) ∈ B.record ↑(univ : Finset Reader) :=
  ⟨_,mem_univ _,by dsimp only; rw [B.owned]⟩

theorem single (p : Reader) : (missing (B.record ↑(univ : Finset Reader))).card < ({p} : Finset Reader).card := by
  have hh := B.misses
  rw [card_univ] at hh
  rw [card_singleton]; omega

theorem isolate {E G : Type} {a : Pt} {u j : Hue} {F : Reader → E → G} {t : Pt → G}
    (h : Wave H x i s k) (hc : Contrast univ H) (color : Color S (B.record ↑(univ : Finset Reader)) a u)
    (Y : Run Reader S I R V D → Run Reader S I R V E)
    (locality : ∀ y z j, y.pc j = z.pc j → (Y y).pc j = (Y z).pc j)
    (mem : ∀ y, (Y y).mem = y.mem)
    (knows : ∀ l y, H l y → (Y y).Bound m ∧ Observes (Y y) {B.holder a j} F (t l)) :
    ∃ d, ∀ r, t (pt a (mate u d r)) = t (pt a r) := by
  refine B.matched h hc color (subset_univ _) ?_ (B.single _) Y locality mem knows
  intro p hp; rw [mem_singleton.mp hp,B.owned,patch_copy]

end Bundle

variable {E : Type} {F : Reader → D → E} {t : Pt → E}

def Common (F : Reader → D → E) (t : Pt → E) (m : ℕ) (l : Pt) (x : Run Reader S I R V D) :=
  x.Bound m ∧ Emits x univ F (t l)

theorem common_contrast (m : ℕ) (ht : Varies t) :
    Contrast univ (Common (S := S) (I := I) (R := R) (V := V) F t m) := by
  refine ⟨fun _ _ h p _ => ⟨h.1.next p,h.2.next p⟩,?_⟩
  obtain ⟨l,v,ne⟩ := ht
  refine ⟨l,v,fun x y hx hy hm p q he => ?_⟩
  obtain ⟨j,hj,_,_,_,jp,jq,_⟩ := (show Audience univ univ from ⟨Subset.rfl,many⟩).two p q
  exact ne (hx.2.align hy.2 hx.1 hj hm (he j jp jq))

theorem common_false (h : Wave (Common F t m) x i s k) (ht : Varies t) : False := by
  have hc := common_contrast (I := I) (R := R) (V := V) (S := S) (F := F) m ht
  obtain ⟨y,s',k',hy,_,ho⟩ := h.drive hc (m := m) (h.has 0 k (agrees _ _)).1
  rcases ho with ⟨p,hp,d,hd⟩ | ho
  · obtain ⟨l,v,ne⟩ := ht
    have hh (u) : F p d = t u := (hy.has u k' (agrees _ _)).2 [] p hp d hd
    exact ne ((hh l).symm.trans (hh v))
  obtain ⟨B⟩ := hy.bundle hc ho
  obtain ⟨a,ha⟩ := must_vary ht
  let c := color_of (B.entry a 0) S
  have knows (l y) (hh : Common (S := S) (I := I) (R := R) (V := V) F t m l y) :
      y.Bound m ∧ Observes y {B.holder a 0} F (t l) :=
    ⟨hh.1,fun r _ j _ => hh.2 r j (mem_univ j)⟩
  obtain ⟨d,hd⟩ := B.isolate hy hc c id (fun _ _ _ e => e) (fun _ => rfl) knows
  obtain ⟨j,hj⟩ := ha _ d
  exact hj (hd j)

end TruthMines.Results.CycleLibrary
