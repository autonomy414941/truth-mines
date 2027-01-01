module

public import TruthMines.Results.SetAgreement.Space.Crew
public import TruthMines.Results.SetAgreement.Space.Product

/-!
# A domain determined by the marked coordinates

Start with the bank and the allowed source choices of the marked
coordinates. Close under every step of those workers. Any exterior
choices compatible at the outset remain compatible for the entire
domain. In particular its definition requires no choice of exterior
states.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Marked

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W B : Scene P A V S} {M : Protocol P A V S D} {x y : Marked P A V S}
  {p i : P} {a : Disk.Place P S} {R : Finset P}

def core (x : Marked P A V S) : Marked P A V S :=
  ⟨x.disk.restrict x.crew,x.tag⟩

omit [DecidableEq A] [DecidableEq S] in
@[simp] theorem core_crew (x : Marked P A V S) : x.core.crew = x.crew := rfl

omit [DecidableEq A] [DecidableEq S] in
theorem core_same (h : i ∈ x.crew) : x.core.disk.Same x.disk i :=
  Disk.restrict_in h _

omit [DecidableEq A] [DecidableEq S] in
theorem core_cuts (x : Marked P A V S) :
    x.core.disk.cuts x.crew = x.disk.cuts x.crew :=
  Disk.cuts_same fun _ h => core_same h

omit [DecidableEq A] [DecidableEq S] in
@[simp] theorem core_degree (x : Marked P A V S) : x.core.degree = x.degree :=
  Disk.dim_same fun _ h => core_same h

omit [DecidableEq A] [DecidableEq S] in
@[simp] theorem core_core (x : Marked P A V S) : x.core.core = x.core := by
  have he : x.core.disk.restrict x.crew = x.disk.restrict x.crew :=
    Disk.restrict_eq (x := x.core.disk) (y := x.disk) rfl fun _ h => core_same h
  exact congrArg (fun d => Marked.mk d x.tag) he

inductive Runs (M : Protocol P A V S D) (x : Marked P A V S) :
    (A → V) → (P → S) → Prop
  | start {f} : (∀ i ∈ x.crew, x.disk.select i (f i)) → Runs M x x.disk.mem f
  | read {m f i r} : Runs M x m f → i ∈ x.crew → M.next (f i) = .inspect r →
      Runs M x m (update f i (r m))
  | post {m f i a v t} : Runs M x m f → i ∈ x.crew → M.next (f i) = .write a v t →
      Runs M x (update m a v) (update f i t)

def localScene (W : Scene P A V S) (M : Protocol P A V S D) (x : Marked P A V S) :
    Scene P A V S where
  team := x.crew
  slots := W.slots
  probe := ∅
  extra := W.slots
  floor := W.floor
  cap := W.cap
  back := x.core.disk
  ok := Runs M x

/-- Conditions for transporting a local filling into a larger domain. -/
structure Context (W B : Scene P A V S) (M : Protocol P A V S D) (x : Marked P A V S) :
    Prop where
  fit : B.Fit M x.disk
  slots : B.slots = W.slots
  floor : B.floor = W.floor
  cap : B.cap = W.cap
  sub : x.crew ⊆ B.team
  ordinary : ∀ i ∈ x.crew, i ∉ B.probe
  idle : ∀ i ∈ B.team, i ∉ x.crew → x.disk.act i = none

omit [DecidableEq P] [DecidableEq A] in
theorem Progress.context (h : Progress W M W.team x) : Context W W M x :=
  ⟨h.fit,rfl,rfl,rfl,h.subset,fun _ hi => (h.tagged hi).2.1,
    fun _ hi hn => h.vertical hi (not_crew.mp hn)⟩

def overlay (R : Finset P) (u f : P → S) (i : P) := if i ∈ R then f i else u i

omit [DecidableEq A] [DecidableEq S] [Fintype P] in
theorem overlay_update {i : P} (hi : i ∈ R) (u f : P → S) (s : S) :
    overlay R u (update f i s) = update (overlay R u f) i s := by
  funext j
  by_cases e : j = i
  · subst j; simp [overlay,hi]
  simp [overlay,e]

theorem Context.runs (h : Context W B M x) (g : B.Good M) {m : A → V} {f u : P → S}
    (hu : ∀ i ∈ B.team, i ∉ x.crew → x.disk.select i (u i))
    (hr : Runs M x.core m f) : B.ok m (overlay x.crew u f) := by
  induction hr with
  | start hs =>
    apply h.fit.joint
    intro j hj
    by_cases he : j ∈ x.crew
    · rw [overlay,ite_eq_left he]
      exact ((core_same he).select _).mp (hs j he)
    rw [overlay,ite_eq_right he]
    exact hu _ hj he
  | @read m f i r _ hi he ih =>
    change i ∈ x.crew at hi
    rw [overlay_update hi]
    exact g.read _ _ ih i (h.sub hi) r (by simpa only [overlay,ite_eq_left hi] using he)
  | @post m f i a v t _ hi he ih =>
    change i ∈ x.crew at hi
    rw [overlay_update hi]
    exact g.post _ _ ih i (h.sub hi) a v t (by simpa only [overlay,ite_eq_left hi] using he)

theorem Context.good (h : Context W B M x) (g : B.Good M) :
    (localScene W M x.core).Good M := by
  refine ⟨g.fresh,empty_subset _,by simp [localScene],Subset.rfl,?_,?_,
    fun _ _ hr _ hi _ he => .read hr hi he,fun _ _ hr _ hi _ _ _ he => .post hr hi he,?_⟩
  · intro j
    change W.floor < W.cap j
    rw [← h.floor,← h.cap]
    exact g.pos _
  · intro j hj u hu
    change j ∉ x.crew at hj
    change x.core.core.disk.act j = some u at hu
    simp [core,Disk.restrict,hj] at hu
  intro m f hr i hi
  let : Nonempty S := ⟨f i⟩
  obtain ⟨u,hu⟩ := h.fit.choice
  have hh := h.runs g (u := u) (fun j hj _ => hu j hj) hr
  have hi' : i ∈ x.crew := hi
  simpa only [overlay,ite_eq_left hi'] using g.solo _ _ hh i (h.sub hi')

theorem Context.root (h : Context W B M x) :
    (localScene W M x.core).Fit M x.core.disk := by
  refine ⟨?_,?_,?_,?_,fun _ he => .start he⟩
  · intro j _
    change x.core.disk.Same x.core.core.disk j
    rw [core_core]
    exact ⟨rfl,rfl⟩
  · intro j hj
    exact (core_same (x := x) hj).1.symm ▸ h.fit.full j (h.sub hj)
  · intro j hj u hu
    obtain ⟨ha,hb,hc,hd,hr⟩ := h.fit.valid _ (h.sub hj) _ ((core_same (x := x) hj).2.symm.trans hu)
    have hp := h.ordinary j hj
    have hs := hd.resolve_right fun he => hp he.1
    have he := hr.2 hp
    rw [h.slots] at hs
    rw [h.floor,h.cap] at he
    exact ⟨ha,hb,(core_same (x := x) hj).1.trans hc,.inl hs,fun e => (notMem_empty _ e).elim,fun _ => he⟩
  intro i hi j hj ne u v hu hv
  exact h.fit.distinct _ (h.sub hi) _ (h.sub hj) ne _ _
    ((core_same (x := x) hi).2.symm.trans hu) ((core_same (x := x) hj).2.symm.trans hv)

theorem Context.graft (h : Context W B M x) (g : B.Good M) {z : Disk P A V S}
    (hz : (localScene W M x.core).Fit M z) : B.Fit M (Disk.graft x.crew x.disk z) := by
  have act (j) (hj : j ∈ B.team) (v) (hv : (Disk.graft x.crew x.disk z).act j = some v) :
      j ∈ x.crew ∧ z.act j = some v := by
    by_cases he : j ∈ x.crew
    · exact ⟨he,(Disk.graft_in he _ _).2.symm.trans hv⟩
    rw [(Disk.graft_out he _ _).2,h.idle _ hj he] at hv
    contradiction
  refine ⟨fun j hj => (Disk.graft_out (fun he => hj (h.sub he)) _ _).trans
    (h.fit.outside j hj),?_,?_,?_,?_⟩
  · intro j hj
    by_cases he : j ∈ x.crew
    · rw [(Disk.graft_in he _ _).1]; exact hz.full j he
    rw [(Disk.graft_out he _ _).1]; exact h.fit.full j hj
  · intro j hj v hv
    obtain ⟨he,ha⟩ := act j hj v hv
    obtain ⟨hn,ht,hb,hs,hr⟩ := hz.valid _ he _ ha
    have hp := h.ordinary j he
    have ha' : v.slot ∈ W.slots := hs.resolve_right fun hh => notMem_empty _ hh.1
    have hr' : W.floor < v.rank ∧ v.rank < W.cap v.slot := hr.2 (notMem_empty _)
    rw [← h.slots] at ha'
    rw [← h.floor,← h.cap] at hr'
    exact ⟨hn,ht,(Disk.graft_in he _ _).1.trans hb,.inl ha',fun e => (hp e).elim,fun _ => hr'⟩
  · intro j hj k hk he u v hu hv
    obtain ⟨h1,h2⟩ := act j hj u hu
    obtain ⟨h3,h4⟩ := act k hk v hv
    exact hz.distinct _ h1 _ h3 he _ _ h2 h4
  intro f hf
  have hr := hz.joint f fun j hj => ((Disk.graft_in hj _ _).select _).mp (hf j (h.sub hj))
  have hs := h.runs g (u := f) (fun j hj he => ((Disk.graft_out he _ _).select _).mp (hf j hj)) hr
  rwa [show overlay x.crew f f = f by funext i; simp [overlay]] at hs

end TruthMines.Results.SetAgreement.Space.Marked
