module

public import TruthMines.Results.CycleLibrary.Crop

/-!
# A local lift on the source cycles
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : Queries S I R V} {s : Trials} {w : Keys} {g : Pt → Pt}

def Decodes (x : Queries S I R V) (i : I) (u v : Pattern) :=
  ∀ r, Emits (crop x i) univ (fun _ z => z.recover (u r).color) (v r)

theorem lift_test (hg : Varies g) (h : Wave (After e k g) x i s w) :
    ∃ v, Admissible S v ∧ (∀ r, (v r).color = (e.requests r).color) ∧
      Decodes x i e.requests v := by
  have hx : x.Bound k := (h.has 0 w (agrees _ _)).1.bound
  have ht := crop_bound hx i
  have out (r : Pt) : ∃ t, Emits (crop x i) univ (fun _ z => z.recover (e.requests r).color) t := by
    apply uniform more many ht
    rintro l ⟨p,z,hp⟩
    refine ⟨z.recover (e.requests r).color,?_⟩
    intro l' q _ z' hq
    obtain ⟨t,hf⟩ := finish (bound_run ht (l++l'))
    rw [← run_append] at hf
    obtain ⟨y,s',w',B,hy,he⟩ := crop_finish hg h hf
    obtain ⟨v,_,_,_,_,hv⟩ := B.inferred hg hy r
    have ep := he p
    have eq := he q
    rw [run_append,run_append,retain (retain hp l')] at ep
    rw [run_append,run_append,retain hq] at eq
    rw [Tree.done.inj ep,Tree.done.inj eq]
    exact (hv q).trans (hv p).symm
  choose v hv using out
  obtain ⟨l,hl⟩ := finish ht
  obtain ⟨y,s',w',B,hy,he⟩ := crop_finish hg h hl
  have info (r : Pt) : (v r).Good S ∧ (v r).color = (e.requests r).color ∧
      (∃ j, B.vert j = v r) ∧ ∀ j, (B.vert j).Adj (v r) := by
    obtain ⟨t,hg',hc,ho,ha,hr⟩ := B.inferred hg hy r
    have eq := hv r l none (mem_univ _) _ (he none)
    rw [eq.symm.trans (hr none)]
    exact ⟨hg',hc,ho,ha⟩
  refine ⟨v,⟨fun r => (info r).1,fun j r => ?_⟩,fun r => (info r).2.1,hv⟩
  obtain ⟨q,hq⟩ := (info j).2.2.1
  rw [←hq]; exact (info r).2.2.2 q

def direct (u : Pattern) (h : Admissible {b} u) : Test b := ⟨Equiv.refl _,rfl,u,h⟩

theorem lift_all {y : OpeningPlay S I R V} (hb : 0 < b) (hg : Varies g)
    (h : Wave (Before b k g) y i s w) (ho : Opened y) : Nonempty (Liftable b S) := by
  have hw (u : Pattern) (hu : Admissible {b} u) := start_wave hb h ho (direct u hu)
  choose v hv using fun u hu => lift_test hg (hw u hu)
  refine ⟨⟨v,fun u hu => (hv u hu).1,fun u hu => (hv u hu).2.1,?_⟩⟩
  intro u hu z hz r eq
  have hx : (request y (direct u hu)).Bound k :=
    ((hw u hu).has 0 w (agrees _ _)).1.bound
  have left := (hv u hu).2.2 r
  have right := (hv z hz).2.2 r
  change Emits _ _ (fun _ a => Tag.recover a (z r).color) _ at right
  rw [←eq] at right
  apply left.align right (crop_bound hx _) (mem_univ (copy r 0)) rfl
  have pe : (direct u hu).vertex (copy r 0) = (direct z hz).vertex (copy r 0) :=
    ((direct u hu).vertex_of_line (patch_copy r 0)).trans
      (eq.trans ((direct z hz).vertex_of_line (patch_copy r 0)).symm)
  simp only [crop,request,appendCode,pe]; rfl

theorem required {y : OpeningPlay S I R V} (hb : b.Prime) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : Sound b y k) (hm : Mixed b y) : b ∈ S := by
  obtain ⟨_,_,_,_,_,hg,h,ho⟩ := returned hb.pos hs hm
  obtain ⟨L⟩ := lift_all hb.pos hg h ho
  exact L.mem hb hp

end TruthMines.Results.CycleLibrary
