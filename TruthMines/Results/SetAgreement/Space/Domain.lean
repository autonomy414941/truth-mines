module

public import TruthMines.Core.Distributed.ExecutionCells.PriorityCells
public import TruthMines.Results.SetAgreement.Protocol

/-!
# Domains of configurations

The ordinary workers stop at the first write outside the specified
slots, including when those extra slots are readable. One distinguished
worker can have a larger set of slots. Whenever it has an active write
its priority is the specified floor, below every ordinary active write.

The configuration domain need not be finite. Closure under one step and
the existence of solo paths are the only progress assumptions used in
the induction.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type}

structure Scene (P A V S : Type) where
  team : Finset P
  slots : Finset A
  probe : Finset P
  extra : Finset A
  floor : ℚ
  cap : A → ℚ
  back : Disk P A V S
  ok : (A → V) → (P → S) → Prop

def Fresh (M : Protocol P A V S D) : Prop :=
  ∀ s a v t, M.next s = .write a v t → s ≠ t

inductive Path [DecidableEq A] (M : Protocol P A V S D) : (A → V) → S → Prop
  | done {m s d} : M.next s = .decided d → Path M m s
  | read {m s r} : M.next s = .inspect r → Path M m (r m) → Path M m s
  | post {m s a v t} : M.next s = .write a v t → Path M (update m a v) t → Path M m s

def Posted (M : Protocol P A V S D) (s : S) (a : A) :=
  ∃ v t, M.next s = .write a v t

namespace RegisterDisk

open TruthMines.Core.Distributed.ExecutionCells.Space.Disk (Place)

def Ready (x : Disk P A V S) (M : Protocol P A V S D) (i : P) (a : A) :=
  ∃ s, x.box i = {s} ∧ Posted M s a

theorem Ready.cut [DecidableEq P] [DecidableEq A] [DecidableEq S]
    {T : Finset P} {x : Disk P A V S} {a : Place P S} (ha : a ∈ x.cuts T)
    {M : Protocol P A V S D} {i : P} {b : A} (h : Ready x M i b) :
    Ready (x.cut a) M i b := by
  obtain ⟨s,hs,hb⟩ := h
  exact ⟨s,Disk.fixed_away ha hs,hb⟩

end RegisterDisk

namespace Scene

variable (W : Scene P A V S) (M : Protocol P A V S D)

def Allow (i : P) (a : A) : Prop := a ∈ W.slots ∨ (i ∈ W.probe ∧ a ∈ W.extra)

def Stop (i : P) (s : S) : Prop :=
  (∃ d, M.next s = .decided d) ∨ ∃ a, Posted M s a ∧ ¬ W.Allow i a

def Dead (x : Disk P A V S) : Prop :=
  ∃ i ∈ W.team, ∃ s, x.box i = {s} ∧ W.Stop M i s

def Covers (x : Disk P A V S) (a : A) : Prop :=
  ∃ i ∈ W.team, i ∉ W.probe ∧ RegisterDisk.Ready x M i a

def Match (x : Disk P A V S) : Prop := ∀ a ∈ W.slots, W.Covers M x a

def Rank (i : P) (u : Post A V S) : Prop :=
  (i ∈ W.probe → u.rank = W.floor) ∧ (i ∉ W.probe → W.floor < u.rank ∧ u.rank < W.cap u.slot)

def Valid (x : Disk P A V S) (i : P) (u : Post A V S) [DecidableEq S] : Prop :=
  M.next u.src = .write u.slot u.val u.dst ∧ u.src ≠ u.dst ∧ x.box i = {u.src,u.dst} ∧
  W.Allow i u.slot ∧ W.Rank i u

structure Fit [DecidableEq S] (x : Disk P A V S) : Prop where
  outside : ∀ i, i ∉ W.team → x.Same W.back i
  full : Filled W.team x.box
  valid : ∀ i ∈ W.team, ∀ u, x.act i = some u → W.Valid M x i u
  distinct : x.Distinct W.team
  joint : ∀ f, (∀ i ∈ W.team, x.select i (f i)) → W.ok x.mem f

structure Good [DecidableEq P] [DecidableEq A] : Prop where
  fresh : Fresh M
  subset : W.probe ⊆ W.team
  size : W.probe.card ≤ 1
  contains : W.slots ⊆ W.extra
  pos : ∀ a, W.floor < W.cap a
  safe : ∀ i, i ∉ W.team → ∀ u, W.back.act i = some u →
    (u.slot ∈ W.extra → W.floor ≤ u.rank) ∧ (u.slot ∈ W.slots → W.cap u.slot ≤ u.rank)
  read : ∀ m f, W.ok m f → ∀ i ∈ W.team, ∀ r, M.next (f i) = .inspect r →
    W.ok m (update f i (r m))
  post : ∀ m f, W.ok m f → ∀ i ∈ W.team, ∀ a v t, M.next (f i) = .write a v t →
    W.ok (update m a v) (update f i t)
  solo : ∀ m f, W.ok m f → ∀ i ∈ W.team, Path M m (f i)

def Level [DecidableEq S] (b : ℕ) (x : Disk P A V S) : Prop := W.Fit M x ∧ x.dim W.team ≤ b

def Matched [DecidableEq S] (b : ℕ) (x : Disk P A V S) : Prop := W.Level M b x ∧ W.Match M x

variable [DecidableEq P] [DecidableEq A] [DecidableEq S]

def Vanish (b : ℕ) := Move (Disk.bd W.team) (W.Level M b) (W.Level M (b+1)) (W.Dead M)

def Core (b : ℕ) := Move (Disk.bd W.team) (W.Matched M b) (W.Matched M (b+1)) (W.Dead M)

def Reduce (b : ℕ) := Move (Disk.bd W.team) (W.Level M b) (W.Level M (b+1))
  (fun x => W.Dead M x ∨ W.Match M x)

variable {W M} {x : Disk P A V S} {i : P} {a : Disk.Place P S} {u : Post A V S} {s : S}

theorem Dead.cut (h : W.Dead M x) (ha : a ∈ x.cuts W.team) : W.Dead M (x.cut a) := by
  obtain ⟨j,hj,t,ht,hq⟩ := h
  exact ⟨j,hj,t,Disk.fixed_away ha ht,hq⟩

theorem Covers.cut {b : A} (h : W.Covers M x b) (ha : a ∈ x.cuts W.team) :
    W.Covers M (x.cut a) b := by
  obtain ⟨j,hj,hp,hq⟩ := h
  exact ⟨j,hj,hp,hq.cut ha⟩

theorem Match.cut (h : W.Match M x) (ha : a ∈ x.cuts W.team) : W.Match M (x.cut a) :=
  fun _ hb => (h _ hb).cut ha

omit [DecidableEq P] [DecidableEq A] in
theorem Fit.card (h : W.Fit M x) (hi : i ∈ W.team) (hu : x.act i = some u) :
    (x.box i).card = 2 := by
  obtain ⟨_,hne,he,_⟩ := h.valid i hi u hu
  simp [he,hne]

omit [DecidableEq P] [DecidableEq A] in
theorem Fit.inactive (h : W.Fit M x) (hi : i ∈ W.team) (hs : x.box i = {s}) :
    x.act i = none := by
  cases hu : x.act i with
  | none => rfl
  | some u => have := h.card hi hu; simp [hs] at this

omit [DecidableEq P] [DecidableEq A] in
theorem Fit.fixed (h : W.Fit M x) (hi : i ∈ W.team) (hs : x.box i = {s}) (t : S) :
    x.select i t ↔ t = s := by simp [Disk.select,h.inactive hi hs,hs]

omit [DecidableEq P] [DecidableEq A] in
theorem Fit.choice [Nonempty S] (h : W.Fit M x) : ∃ f : P → S, ∀ j ∈ W.team, x.select j (f j) := by
  classical
  have he (j : P) : ∃ t, j ∈ W.team → x.select j t := by
    by_cases hj : j ∈ W.team
    · cases e : x.act j with
      | none =>
        obtain ⟨t,ht⟩ := h.full j hj
        exact ⟨t,fun _ => by simpa [Disk.select,e] using ht⟩
      | some v => exact ⟨v.src,fun _ => by simp [Disk.select,e]⟩
    exact ⟨Classical.arbitrary S,fun hm => (hj hm).elim⟩
  choose f hf using he
  exact ⟨f,hf⟩

theorem Fit.square (h : W.Fit M x) : bind (Disk.bd W.team x) (Disk.bd W.team) = 0 :=
  Disk.bd_bd h.distinct fun _ hi _ hu => h.card hi hu

end Scene

end TruthMines.Results.SetAgreement.Space
