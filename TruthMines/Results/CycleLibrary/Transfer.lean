module

public import TruthMines.Results.CycleLibrary.Delay

/-!
# Returning to complete physical executions
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

namespace Library
variable {I R V U : Type} {S T : Set ℕ} {M : Library S I R V U} {b N k m : ℕ}
  {e : Test b} {p q : Reader} {d : Hue} {l : List Reader}
variable {z : Finals S I R V}

theorem full_run (h : M.Full e d N (M.play e d l) z) (r : List Reader) :
    M.Full e d N (M.play e d (l++r)) (z.run r) := by
  induction r using List.reverseRecOn with
  | nil => simpa
  | append_singleton r p ih =>
    rw [←List.append_assoc,run_append]
    simpa only [play,System.run,List.foldl_append,List.foldl_cons,List.foldl_nil,run_cons,run_nil] using
      full_step ih p

def Cap (M : Library S I R V U) (b N : ℕ) :=
  ∀ (e : Test b) (d : Hue), ∃ n ≤ N, (M.machine e d).Depth (M.play e d []) n

theorem reports (h : M.Passes T) (hb : b ∈ T) (cap : M.Cap b N)
    (hl : Only markers l) (ho : Opened ((M.plan N).run l))
    (e : Test b) (d : Hue) (r u : List Reader) :
    let z := (launch ((request ((M.plan N).run l) e).run r) d).run u
    ∃ a : Name, (∀ p ∈ markers, Only {p} l → some a = p) ∧
      ∀ p v, z.pc p = .done v → v = (e.coarseAt p a.x,e.fineAt p d a.x) := by
  intro z
  obtain ⟨m,hm,hd⟩ := cap e d
  obtain ⟨t,ht,ht'⟩ := delayed hd hm l
  have htA (A : Finset Reader) (ha : Only A l) : Only A t :=
    fun p hp => ha p (List.mem_toFinset.mp (ht p hp))
  have hs := (h b hb e d).2 t (htA _ hl) (delivered ht' ho)
  obtain ⟨v,_,hv⟩ := append_run (request ((M.plan N).run l) e) r (fun _ => respond d)
  have link : M.Full e d N (M.play e d (t++(v++u))) z := by
    have := full_run (open_full ht') (v++u)
    rw [run_append,launch,hv] at this; exact this
  have hz : z.Bound (3*N) := by
    obtain ⟨w,hw⟩ := M.extension N e d l r
    unfold z; rw [←hw]; exact bound_run (bound_run (M.final_bound N e d) _) _
  obtain ⟨w,hw⟩ := finish hz
  have hall := full_run link w
  rw [List.append_assoc] at hall
  choose result hr using hw
  choose out hm using fun p => full_done hall (hr p)
  obtain ⟨a,ha,first⟩ := hs _ out (fun p => (hm p).1)
  refine ⟨a,fun p hp he => first p hp (htA _ he),fun p v he => ?_⟩
  exact (Tree.done.inj ((retain he w).symm.trans (hr p))).trans
    ((hm p).2.symm.trans (ha.correct hb p))

theorem sound (h : M.Passes T) (hb : b ∈ T) (cap : M.Cap b N) :
    Sound b (M.plan N) (3*N) := by
  refine ⟨M.front_bound _,?_,fun l _ e => M.request_run _ e l,?_⟩
  · intro l _ p _ q v f e
    have hp := M.plain_play N l p
    rw [e,Plain] at hp
    exact hp.1 q v rfl
  · intro l hl ho e
    refine ⟨M.request_run N e l,?_,?_⟩
    · intro r d
      obtain ⟨w,he⟩ := M.extension N e d l r
      rw [←he]; exact bound_run (M.final_bound N e d) _
    · intro r d w
      obtain ⟨a,_,ha⟩ := reports h hb cap hl ho e d r w
      exact ⟨a.x,ha⟩

theorem mixed (h : M.Passes T) (hb : b ∈ T) (pos : 0 < b) (cap : M.Cap b N) :
    Mixed b (M.plan N) := by
  rintro ⟨v,he⟩
  have all (a : Name) : v = a.x := by
    let p : Reader := some a
    have hp : p ∈ markers := by simp [p]
    let l := List.replicate (3*N) p
    have alone : Only {p} l := fun _ h => mem_singleton.mpr (List.mem_replicate.mp h).2
    have hl : Only markers l := fun q hq => (mem_singleton.mp (alone q hq)).symm ▸ hp
    let x := (M.plan N).run l
    obtain ⟨o,ho⟩ := solo _ p (M.front_bound N p)
    have open_ : Opened x := ⟨p,hp,o,ho⟩
    let e := Test.standard pos 0
    have hs := sound h hb cap
    have legal := hs.legal l hl open_ e
    have hf := (he.run hl).joint pos (hs.run hl) open_ e
    obtain ⟨r,hr,hv⟩ := hf.reached legal
    obtain ⟨s,hz⟩ := hr none
    obtain ⟨u,hu⟩ := finish (legal.lasts r 0)
    obtain ⟨z,hz'⟩ := hu none
    obtain ⟨a',ha',he'⟩ := reports h hb cap hl open_ e 0 r u
    have eq := Option.some.inj (show some a' = some a from ha' p hp alone)
    have hh := (hv _ _ hz).symm.trans ((seen hz hz').symm.trans (congrArg Prod.fst (he' _ _ hz')))
    simpa [Test.coarseAt,block,eq] using hh
  exact (by decide : (0 : Pt) ≠ 1) ((all (markName 0)).symm.trans (all (markName 1)))

end Library

end TruthMines.Results.CycleLibrary
