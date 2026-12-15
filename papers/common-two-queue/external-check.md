# Checking the published TCS-3416 statement

This appendix to [Wait-free FIFO queues from registers and test-and-set](main.tex) gives a Lean proof of [`AtlasA.Shared.TCS3416`](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Shared.lean#L77) using [`waitFreeExactFIFO`](../../TruthMines/CommonTwoQueue/Main.lean). It is an optional check against an independent formal specification. The queue construction and its correctness proof in [`TruthMines/CommonTwoQueue`](../../TruthMines/CommonTwoQueue/README.md) build with the repository dependencies alone.

Three steps connect the two models.

1. `Turing.toTM` implements a finite table of counter instructions on the specified multitape Turing machine. Each work tape carries a permanent mark at the origin. Its head position represents the current counter. The number of tapes is fixed by the largest counter index in the finite program.
2. `prog` uses that machine to compute the next-action code. The proof checks the numeral encoding, the tags, the binary arguments and results, and the continuation word. `sync` relates the configurations after every event on every schedule. It tracks the two memory banks, each process's private word, pending calls and the exact invocation and return times. A request to propose is ignored by the reference queue and projects to a pause.
3. `Recorded.linear` transfers the legal FIFO order to the reference call history. `solves` supplies the program before quantifying over schedules and transfers each pending call's termination under infinitely many ticks of its process.

## Reproduction with Lean 4.35.0

Use the repository root and a fresh `.lake/queue-check` directory. The commands below fetch [the pinned TCS500 sources](https://github.com/vaclavrozhon/TCS500/tree/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA) without changing the project's Lake configuration. The single compatibility edit opens classical decidability locally at the unrelated hypergraph problem `TCS0946` in `Finite.lean`. Both `Shared.lean` and `Computation.lean` are unchanged. The final commands extract and check the Lean block in this appendix.

```sh
set -eu
d=.lake/queue-check
files='Computation Circuits Finite Automata Logic Graphs Uniform Network Trees Streams More Transducers Models Languages Shared'
base=https://raw.githubusercontent.com/vaclavrozhon/TCS500/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA
mkdir -p "$d/GroupA"
for f in $files
do
  curl -fsSL --retry 3 "$base/$f.lean" -o "$d/GroupA/$f.lean"
done
sed -i '/^def TCS0946/i open scoped Classical in' "$d/GroupA/Finite.lean"
awk '/^```lean$/{inside=1; next} /^```$/{inside=0} inside' \
  papers/common-two-queue/external-check.md > "$d/CheckQueue.lean"
echo '64fc7f22b31466ecb3c53d8a179535356e8105ca14908e2816543090552d89f2  .lake/queue-check/CheckQueue.lean' | sha256sum -c -
lake build TruthMines.CommonTwoQueue.Main Mathlib.Data.Fintype.EquivFin Mathlib.Data.Finset.Max \
  Mathlib.Data.Nat.Bitwise Mathlib.Data.Nat.Size \
  $(awk '/^import Mathlib/{print $2}' "$d"/GroupA/*.lean | sort -u)
export LEAN_PATH="$d:$(lake env printenv LEAN_PATH)"
for f in $files
do
  lean -R "$d" -o "$d/GroupA/$f.olean" "$d/GroupA/$f.lean"
done
lean -DautoImplicit=false -R "$d" "$d/CheckQueue.lean"
```

The two axiom reports give only `[propext, Classical.choice, Quot.sound]`. Two deprecated imports in the external files `Circuits.lean` and `Models.lean` produce warnings.

## Optional export check

The following check uses `leanexport`, Nanoda, both Lean checker binaries and Lean4Lean on the same proof and its transitive dependencies. With the binaries on the search path and the files from the preceding step, the commands below returned success. Nanoda checked 11,162 declarations with hard failure enabled for any further axiom.

```sh
set -eu
d=.lake/queue-check
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_PATH="$d:$(lake env printenv LEAN_PATH)"
lean -DautoImplicit=false -R "$d" -o "$d/CheckQueue.olean" "$d/CheckQueue.lean"
leanexport CheckQueue -- CommonTwoCheck.solves > "$d/checked.ndjson"
cat > "$d/config.json" <<'JSON'
{
  "export_file_path": ".lake/queue-check/checked.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "pp_declars": ["AtlasA.Shared.TCS3416", "CommonTwoCheck.solves", "TruthMines.CommonTwoQueue.waitFreeExactFIFO"]
}
JSON
nanoda_bin "$d/config.json"
leanchecker --from-export "$d/checked.ndjson"
leanchecker-paranoid --from-export "$d/checked.ndjson"
lean4lean --import "$d/checked.ndjson"
```

## Standalone proof of the reference declaration

```lean
import GroupA.Shared
import TruthMines.CommonTwoQueue.Main
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

/- One permanent mark at the origin of each tape. A counter is the
   distance of the head from its mark, always to the right or at zero. -/

namespace CommonTwoCheck.Turing

open AtlasA
open TruthMines.CommonTwoQueue.Counter

noncomputable section

variable {L : Type} [Fintype L] {m : Nat}

def size : Op L → Nat
  | .add i _ | .test i .. => i+1
  | _ => 0

def pos (l : L) := ((Fintype.equivFin L) l).succ

def mark (j : Int) : Fin 2 := if j = 0 then 1 else 0
def still (_ : Fin m) : Motion := .stay

def step (op : Op L) (sym : InSym) (v : Fin m → Fin 2) :
    Operation (Fin (Fintype.card L+1)) (Fin 2) (Fin m) :=
  match op with
  | .halt => .halt true
  | .go l => .step (pos l) .stay v still none
  | .add i l => .step (pos l) .stay v (fun j => if j.val=i then .right else .stay) none
  | .test i dec l r =>
    if h : i < m then
      if v ⟨i,h⟩ = 1 then .step (pos l) .stay v still none
      else .step (pos r) .stay v (fun j => if dec && j.val=i then .left else .stay) none
    else .halt false
  | .get l k r =>
    match sym with
    | .bit b => .step (pos (if b then r else k)) .right v still none
    | _ => .step (pos l) .stay v still none
  | .put b l => .step (pos l) .stay v still (some b)

def bound (c : L → Op L) := Finset.univ.sup fun i => size (c i)

def build (l : L) (c : L → Op L) : TM :=
  ⟨Fintype.card L, 1, bound c, fun q a v => .one (Fin.cases
    (.step (pos l) .right (fun _ => 1) still none)
    (fun j => step (c ((Fintype.equivFin L).symm j)) a v) q)⟩

def Fits (x : Bits) (i : Int) (xs : Bits) :=
  ∃ h : Nat, h ≤ x.length ∧ i = (h:Int)+1 ∧ x.drop h = xs

def loc (x : Bits) (i : Int) (d : Motion) :=
  max 0 (min (↑(x.length+1 : Nat)) (shift i d))

variable {x xs : Bits} {i : Int} {s t : Store} {op : Op L} {l : L}

theorem stay (h : Fits x i xs) : Fits x (loc x i .stay) xs := by
  obtain ⟨a, b, e, f⟩ := h
  exact ⟨a, b, by simp only [loc,shift]; omega, f⟩

theorem symbol (h : Fits x i xs) :
    symbolAt x i = match xs.head? with | none => .right | some b => .bit b := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  simp [symbolAt, show ¬(a:Int)+1 ≤ 0 by omega, List.head?_drop]
  cases x[a]? <;> rfl

theorem right {b : Bool} (h : Fits x i (b :: xs)) : Fits x (loc x i .right) xs := by
  obtain ⟨a, ha, rfl, e⟩ := h
  have lt : a < x.length := by
    by_contra! h
    rw [List.drop_eq_nil_of_le h] at e
    contradiction
  rw [List.drop_eq_getElem_cons lt] at e
  exact ⟨a+1, lt, by simp only [loc,shift]; omega, (List.cons.inj e).2⟩

def see (m : Nat) (s : Store) (j : Fin m) := mark (s.cell j.val)
def emit (s : Store) (e : Option Bool) := match e with
  | none => s.outRev | some b => b :: s.outRev

theorem follow (h : Fits x i s.input) (a : op.act s = some (l,t)) (b : size op ≤ m) :
    ∃ d v e, step op (symbolAt x i) (see m s) = .step (pos l) d (see m s) v e ∧
      Fits x (loc x i d) t.input ∧
      (∀ j, shift (s.cell j.val) (v j) = (t.cell j.val : Int)) ∧ emit s e = t.outRev := by
  cases op with
  | halt => contradiction
  | go k =>
    cases a
    exact ⟨_, _, _, rfl, stay h, fun _ => rfl, rfl⟩
  | add r k =>
    cases a
    refine ⟨_, _, _, rfl, stay h, fun j => ?_, rfl⟩
    by_cases q : j.val = r <;> simp [q, shift, Store.inc]
  | test r dec k u =>
    have lt : r < m := b
    by_cases eq : s.cell r = 0
    · simp [Op.act, eq] at a
      obtain ⟨rfl, rfl⟩ := a
      refine ⟨_, still, none, ?_, stay h, fun _ => rfl, rfl⟩
      simp [step, lt, see, mark, eq]
    · simp [Op.act, eq] at a
      obtain ⟨rfl, rfl⟩ := a
      refine ⟨.stay, fun j => if dec && j.val=r then .left else .stay, none, ?_, ?_, ?_, ?_⟩
      · simp [step, lt, see, mark, eq]
      · cases dec <;> exact stay h
      · intro j
        cases dec
        · rfl
        · by_cases q : j.val = r
          · simp [q, shift, Store.dec]; omega
          · simp [q, shift, Store.dec]
      · cases dec <;> rfl
  | get k u w =>
    cases eq : s.input with
    | nil =>
      simp [Op.act, eq] at a
      obtain ⟨rfl, rfl⟩ := a
      exact ⟨.stay, still, none, by rw [symbol h, eq]; rfl, stay h, fun _ => rfl, rfl⟩
    | cons b bs =>
      simp only [Op.act, eq, Option.some.injEq, Prod.mk.injEq] at a
      obtain ⟨rfl, rfl⟩ := a
      refine ⟨.right, still, none, by rw [symbol h, eq]; rfl, ?_, fun _ => rfl, rfl⟩
      rw [eq] at h
      simpa [Store.drop, eq] using right h
  | put b k =>
    cases a
    exact ⟨_, _, _, rfl, stay h, fun _ => rfl, rfl⟩

def result {M : TM} (x y : Bits) (z : Config M) : Prop :=
  ∃ fuel r, M.exec x (fun _ => false) fuel z = some r ∧ r.output = y

variable {y : Bits}

theorem next {M : TM} (z : Config M) {q d w u e}
    (h : M.table z.q (symbolAt x z.p) (fun i => z.tape i (z.head i)) =
      .one (.step q d w u e))
    (k : ∀ t : Config M, t.q = q → t.p = loc x z.p d →
      (∀ j, t.head j = shift (z.head j) (u j)) →
      (∀ j r, t.tape j r = if r = z.head j then w j else z.tape j r) →
      t.outRev = (match e with | none => z.outRev | some b => b :: z.outRev) →
      result x y t) : result x y z := by
  let head j := shift (z.head j) (u j)
  let t : Config M := ⟨q,loc x z.p d,head,fun j r => if r = z.head j then w j else z.tape j r,
    fun j => min (z.lo j) (head j), fun j => max (z.hi j) (head j), z.trail,
    match e with | none => z.outRev | some b => b :: z.outRev⟩
  obtain ⟨n,r,g,a⟩ := k t rfl rfl (fun _ => rfl) (fun _ _ => rfl) (by cases e <;> rfl)
  refine ⟨n+1,r,?_,a⟩
  rw [TM.exec, h]
  cases e <;> exact g

variable {l₀ : L} {c : L → Op L}

structure Good (x : Bits) (l : L) (s : Store) (z : Config (build l₀ c)) : Prop where
  state : z.q = pos l
  input : Fits x z.p s.input
  head : ∀ j, z.head j = s.cell j.val
  tape : ∀ j r, z.tape j r = mark r
  out : z.outRev = s.outRev

theorem simulate (h : Outputs c y l s) (z : Config (build l₀ c))
    (g : Good x l s z) : result x y z := by
  induction h generalizing z with
  | @done l s a f =>
    have w : (build l₀ c).table z.q (symbolAt x z.p) (fun i => z.tape i (z.head i)) =
        .one (.halt true) := by simp [build, g.state, pos, a, step]
    refine ⟨1, ⟨true,spaceUsed z,z.trail,z.outRev.reverse⟩, ?_, by simpa [g.out] using f⟩
    rw [TM.exec, w]
  | @more l s k t a _ ih =>
    have b : size (c l) ≤ bound c := Finset.le_sup (f := fun i => size (c i)) (Finset.mem_univ l)
    obtain ⟨d,v,e,w,r,h',o⟩ := follow g.input a b
    have readout : (fun i => z.tape i (z.head i)) = see (bound c) s := by
      funext j
      rw [g.tape, g.head]; rfl
    have ht : (build l₀ c).table z.q (symbolAt x z.p) (fun i => z.tape i (z.head i)) =
        .one (.step (pos k) d (see (bound c) s) v e) := by
      rw [readout, g.state]
      simp only [build, pos, Fin.cases_succ, Equiv.symm_apply_apply]
      exact congrArg Branch.one w
    refine next z ht (fun u eq ep eh et eo => ih u ⟨eq, ep.symm ▸ r, ?_, ?_, ?_⟩)
    · intro j
      rw [eh, g.head]; exact h' j
    · intro j p
      have pin (a q : Int) : (if a = q then mark q else mark a) = mark a := by
        split <;> simp_all only
      rw [et, g.tape, g.head]
      exact pin p (s.cell j.val)
    · rw [eo, g.out, ← o]
      cases e <;> rfl

theorem toTM {f : Bits → Bits} (h : TruthMines.CommonTwoQueue.Counter.Computed f) :
    AtlasA.Computed f := by
  obtain ⟨L,fin,l,c,h⟩ := h
  refine ⟨build l c, fun q a t => ⟨_,rfl⟩, fun x => ?_⟩
  have boot : (build l c).table (initial (build l c)).q
      (symbolAt x (initial (build l c)).p)
      (fun i => (initial (build l c)).tape i ((initial (build l c)).head i)) =
      .one (.step (pos l) .right (fun _ => 1) still none) := rfl
  refine next _ boot (fun z eq ep eh et eo => simulate (h x) z ⟨eq, ?_, ?_, ?_, eo⟩)
  · refine ⟨0, Nat.zero_le _, ?_, rfl⟩
    rw [ep]; simp only [loc, initial, shift]; omega
  · intro j; rw [eh]; rfl
  · intro j r; rw [et]; rfl

end
end CommonTwoCheck.Turing

namespace CommonTwoCheck
open TruthMines.CommonTwoQueue
open AtlasA.Shared hiding Request

/- The two numeral and action encodings agree, including at zero. -/
theorem numeral (k : ℕ) : AtlasA.bin k = Frame.digits k := by
  by_cases z : k = 0
  · subst k; rfl
  have sz : k.log2 + 1 = k.bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.le_antisymm ((Nat.log2_lt z).mpr (Nat.lt_size_self k))
      (Nat.size_le.mpr Nat.lt_log2_self)
  simp only [AtlasA.bin, Frame.digits, z, ↓reduceIte, sz]
  apply List.ext_getElem
  · simp
  · intro j h h'
    simp [Nat.testBit_eq_inth]
    exact List.getI_eq_getElem _ _

def external : Frame.Action → Action
  | .read r p => .read r p
  | .write r v p => .write r v p
  | .test r p => .tas r p
  | .ret v p => .ret v p

theorem codes (a : Frame.Action) : (external a).code = a.code := by
  cases a <;> simp only [external,Action.code,Frame.Action.code,AtlasA.codeNat,
    numeral, Frame.code] <;> rfl

variable {n : ℕ} {d : Driver n Raw RawReply}

def prog (c : Controller d) : Program where
  next s := external (c.next s)
  effective := by
    simp only [codes]
    exact Turing.toTM c.computed

abbrev Real (n : ℕ) := Execution n Raw RawReply RawMemory

def req : Request → AtlasA.Shared.Request
  | .enqueue x => .enqueue x
  | .dequeue => .dequeue

def command : Sched n → Command n
  | .invoke i (.enqueue x) => .invoke i (.enqueue x)
  | .invoke i .dequeue => .invoke i .dequeue
  | .invoke _ (.propose _) => .pause
  | .tick i => .tick i

variable {a : Real n} {t b : ℕ} {j k : Job n} {v w : Call n} {x : Request} {y : Answer}

/- A job is identified externally by the time of its accepted invocation.
   Keep the exact return time and bits in both directions. -/
structure Link (a : Real n) (t : ℕ) (j : Job n) (v : Call n) : Prop where
  who : v.who = j.1
  lt : v.start < t
  start : ∃ x, a.event v.start = .start j x ∧ v.arg = req x
  endAt : ∀ u r, v.result = some (u,r) ↔ u < t ∧
    ∃ y, a.event u = .finish j y ∧ r = Frame.result y

theorem Link.invoked (h : Link a t j v) : a.Invoked t j :=
  ⟨_,h.lt,_,h.start.choose_spec.1⟩

theorem Link.identifier (h : Link a t j v) (g : Link a t k w) (e : v.start = w.start) :
    j = k := by
  obtain ⟨x, i, _⟩ := h.start
  obtain ⟨y, f, _⟩ := g.start
  rw [e, f] at i
  cases i; rfl

theorem Link.unique (h : Link a t j v) (g : Link a t j w) : v = w := by
  obtain ⟨x, i, hx⟩ := h.start
  obtain ⟨y, f, hy⟩ := g.start
  obtain ⟨eq,rfl⟩ := Execution.start_unique i f
  have out : v.result = w.result := by
    cases e : v.result with
    | none =>
      cases b : w.result with
      | none => rfl
      | some p =>
        have := (h.endAt p.1 p.2).mpr ((g.endAt p.1 p.2).mp b)
        rw [e] at this; contradiction
    | some p => exact ((g.endAt p.1 p.2).mpr ((h.endAt p.1 p.2).mp e)).symm
  have who := h.who.trans g.who.symm
  have arg := hx.trans hy.symm
  cases v; cases w; congr

theorem Link.later (h : Link a t j v) (g : ∀ y, a.event t ≠ .finish j y) :
    Link a (t+1) j v := by
  refine ⟨h.who, Nat.lt_succ_of_lt h.lt, h.start, fun u r => ?_⟩
  rw [h.endAt]
  constructor
  · exact fun a => ⟨Nat.lt_succ_of_lt a.1,a.2⟩
  · rintro ⟨lt, y, e, rfl⟩
    exact ⟨lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun eq => g y (eq ▸ e)), y,e,rfl⟩

structure Recorded (a : Real n) (t : ℕ) (hs : List (Call n)) : Prop where
  sound : ∀ v ∈ hs, ∃ j, Link a t j v
  full : ∀ j, a.Invoked t j → ∃ v ∈ hs, Link a t j v

variable {hs : List (Call n)}

theorem Recorded.update (h : Recorded a t hs) (f : Call n → Call n)
    (none : ∀ j x, a.event t ≠ .start j x)
    (advance : ∀ {j v}, Link a t j v → Link a (t+1) j (f v)) :
    Recorded a (t+1) (hs.map f) := by
  constructor
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,g⟩ := h.sound v hv
    exact ⟨j, advance g⟩
  · rintro j ⟨u,lt,x,e⟩
    have ne : u ≠ t := fun eq => none j x (eq ▸ e)
    obtain ⟨v,hv,g⟩ := h.full j ⟨u,by omega,x,e⟩
    exact ⟨_,List.mem_map_of_mem hv,advance g⟩

theorem Recorded.same (h : Recorded a t hs)
    (none : ∀ j x, a.event t ≠ .start j x) (no : ∀ j y, a.event t ≠ .finish j y) :
    Recorded a (t+1) hs := by
  simpa using h.update id none (fun {j v} z => z.later (no j))

theorem Recorded.start (h : Recorded a t hs) (e : a.event t = .start j x) :
    Recorded a (t+1) (hs ++ [⟨j.1, req x,t,none⟩]) := by
  have fresh : Link a (t+1) j ⟨j.1,req x,t,none⟩ := by
    refine ⟨rfl, Nat.lt_succ_self _, ⟨x,e,rfl⟩, fun u r => ⟨by simp, ?_⟩⟩
    rintro ⟨lt, y, g, _⟩
    have le := a.phase_mono j.1 (Nat.le_of_lt_succ lt)
    dsimp only at le
    rw [(Execution.phase_finish g).1, (Execution.phase_start e).1] at le
    omega
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨k,g⟩ := h.sound v hv
      exact ⟨k, g.later (by simp [e])⟩
    · rw [List.mem_singleton.mp hv]; exact ⟨_,fresh⟩
  · rintro k ⟨u,lt,z,g⟩
    by_cases q : u = t
    · subst u; rw [e] at g; cases g
      exact ⟨_,by simp,fresh⟩
    · obtain ⟨v,hv,l⟩ := h.full k ⟨_,by omega,z,g⟩
      exact ⟨v,List.mem_append_left _ hv,l.later (by simp [e])⟩

theorem Recorded.finish (h : Recorded a t hs) (e : a.event t = .finish j y)
    (start : a.event b = .start j x) :
    Recorded a (t+1) (hs.map fun v => if v.start=b then
      {v with result:=some (t,Frame.result y)} else v) := by
  apply h.update _ (by simp [e])
  intro k v f
  obtain ⟨arg,i,r⟩ := f.start
  split
  · next eq =>
    rw [eq,start] at i
    cases i
    refine ⟨f.who,Nat.lt_succ_of_lt f.lt,⟨_,eq ▸ start,r⟩, fun u z => ?_⟩
    constructor
    · intro a
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj a)
      exact ⟨Nat.lt_succ_self _,_,e,rfl⟩
    · rintro ⟨_,y',g,rfl⟩
      obtain ⟨rfl,rfl⟩ := Execution.finish_unique e g
      rfl
  · next ne =>
    apply f.later
    intro w q
    rw [e] at q; cases q
    exact ne (Execution.start_unique i start).1

theorem fifo_step {q u : List Bits} (h : Queue.FIFO q x y u) :
    fifo q (req x) = some (Frame.result y,u) := by cases h <;> rfl

theorem seq_of_legal {w : Queue.Work n} (cov : a.Covers t w) (f : Job n → Call n)
    {js : List (Job n)} {q u : List Bits} (ok : Queue.Legal w js q u)
    (link : ∀ j ∈ js, Link a t j (f j)) : sequential q (js.map f) := by
  induction ok with
  | nil => trivial
  | @cons j js q u v h _ ih =>
    have g := link j List.mem_cons_self
    obtain ⟨x,e,r⟩ := g.start
    refine ⟨Frame.result (w.output j),u,?_,?_,ih fun i hi => link i (List.mem_cons_of_mem _ hi)⟩
    · have eq := fifo_step h
      rw [cov.arguments _ g.lt _ _ e, ← r] at eq
      exact eq
    · intro l b hb
      obtain ⟨lt,y,fin,rfl⟩ := (g.endAt l b).mp hb
      rw [(cov.responses _ lt _ _ fin).2]

theorem Recorded.linear (hn : 0 < n) (h : Recorded a t hs) (ok : a.Linearizable t) :
    linearizable hs := by
  obtain ⟨w,cov,js,nd,mem,pair,_,legal⟩ := ok
  have : Nonempty (Call n) := ⟨⟨⟨0,hn⟩,.dequeue,0,none⟩⟩
  have names (j : Job n) (m : j ∈ js) := h.full j ((cov.jobs j).mp ((mem j).mp m))
  choose! f hf l using names
  refine ⟨js.map f, ?_, ?_, ?_, ?_, seq_of_legal cov f legal l⟩
  · rw [List.map_map]
    exact nd.map_on fun i hi j hj => (l i hi).identifier (l j hj)
  · intro v hv
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hv
    exact hf _ m
  · intro v hv _
    obtain ⟨j,g⟩ := h.sound v hv
    have m := (mem j).mpr ((cov.jobs j).mpr g.invoked)
    exact List.mem_map.mpr ⟨_,m,(l _ m).unique g⟩
  · apply List.pairwise_map.mpr
    apply pair.imp_of_mem
    rintro i j hi hj no ⟨b,v,e,lt⟩
    obtain ⟨bt,y,g,_⟩ := ((l j hj).endAt b v).mp e
    obtain ⟨x,s,_⟩ := (l i hi).start
    exact no (.inr ⟨b,bt,_,(l i hi).lt,lt,⟨_,g⟩,x,s⟩)

end CommonTwoCheck

namespace CommonTwoCheck
open TruthMines.CommonTwoQueue
open AtlasA.Shared hiding Request

variable {n : ℕ} {d : Driver n Raw RawReply}

abbrev Ours (n : ℕ) := TruthMines.CommonTwoQueue.System n RawReply RawMemory

def At (c : Controller d) (a : Real n) (i : Fin n) (u : Thread RawReply) (p : Bits)
    (pend : Option ℕ) : Prop :=
  match u.busy with
  | none => p = Frame.ready (i,u.count) ∧ pend = none
  | some (x,rs) => ∃ birth, pend = some birth ∧ a.event birth = .start (i,u.count) x ∧
      c.busy (i,u.count) x rs p

/- One lockstep relation, including the private word, active birth time,
   public memory and the entire list of calls. -/
structure Match (c : Controller d) (a : Real n) (t : ℕ) (u : Ours n) (s : Sys n) : Prop where
  reg : s.reg = u.memory.reg
  bit : s.bits = u.memory.bit
  thread : ∀ i, At c a i (u.thread i) (s.priv i) (s.pending i)
  record : Recorded a t s.history

variable {c : Controller d} {a : Real n} {t : ℕ} {u : Ours n} {s : Sys n} {i : Fin n}
  {p : Bits} {r : Thread RawReply} {b : Option ℕ}

theorem changed (h : Match c a t u s) (g : At c a i r p b) :
    ∀ j, At c a j (Function.update u.thread i r j)
      (Function.update s.priv i p j) (Function.update s.pending i b j) := by
  intro j
  by_cases eq : j = i
  · subst j; simpa using g
  · simpa [eq] using h.thread j

theorem same (h : Match c a t u s) (g : At c a i r p (s.pending i)) :
    ∀ j, At c a j (Function.update u.thread i r j)
      (Function.update s.priv i p j) (s.pending j) := by
  simpa using changed h g

theorem idle (h : Match c a t u s) (e : a.event t = .idle) :
    Match c a (t+1) u s :=
  ⟨h.reg,h.bit,h.thread,h.record.same (by simp [e]) (by simp [e])⟩

theorem call (h : Match c a t u s) (x : Request)
    (e : a.event t = u.issue RAM.hardware d (.invoke i x)) :
    Match c a (t+1) (u.respond RAM.hardware (a.event t))
      (execute (prog c) none false id t (.invoke i (req x)) s) := by
  have g := h.thread i
  have step : execute (prog c) none false id t (.invoke i (req x)) s =
      if (s.pending i).isSome then s else
        {s with
          priv := Function.update s.priv i (Frame.invoke (s.priv i) x),
          pending := Function.update s.pending i (some t), active := Function.update s.active i true,
          history := s.history ++ [⟨i,req x,t,none⟩]} := by
    cases x <;> simp [req, execute] <;> rfl
  rw [step]
  cases eq : (u.thread i).busy with
  | none =>
    simp only [At,eq] at g
    simp only [System.issue,eq] at e
    rw [e, g.2]
    refine ⟨h.reg,h.bit,changed h ?_,h.record.start e⟩
    refine ⟨t,rfl,e,?_⟩
    rw [g.1]
    exact c.start _ _
  | some v =>
    obtain ⟨x',rs⟩ := v
    simp only [At,eq] at g
    obtain ⟨b,w,_⟩ := g
    simp only [System.issue,eq] at e
    rw [e,w]
    exact idle h e

theorem tick (h : Match c a t u s)
    (e : a.event t = u.issue RAM.hardware d (.tick i)) :
    Match c a (t+1) (u.respond RAM.hardware (a.event t))
      (execute (prog c) none false id t (.tick i) s) := by
  have g := h.thread i
  cases eq : (u.thread i).busy with
  | none =>
    simp only [At,eq] at g
    simp only [System.issue,eq] at e
    simp only [e,execute,g.2]
    exact idle h e
  | some v =>
    obtain ⟨x,rs⟩ := v
    simp only [At,eq] at g
    obtain ⟨b,w,inv,busy⟩ := g
    simp only [System.issue,eq] at e
    simp only [execute,w,prog]
    cases op : d (i,(u.thread i).count) x rs with
    | inl y =>
      rw [op] at e
      change a.event t = .finish _ y at e
      rw [e,c.finish busy op]
      refine ⟨h.reg,h.bit,changed h ?_,h.record.finish e inv⟩
      exact ⟨rfl,rfl⟩
    | inr o =>
      rw [op] at e
      change a.event t = .use _ o _ at e
      have hist := h.record.same (by simp [e]) (by simp [e])
      cases o with
      | read k =>
        obtain ⟨p,f,z⟩ := c.read busy op
        rw [e,f]
        refine ⟨h.reg,h.bit,same h ?_, hist⟩
        simp only [eq,Option.map_some,At]
        exact ⟨b,w,inv,by rw [h.reg]; exact z _⟩
      | write k v =>
        obtain ⟨p,f,z⟩ := c.write busy op
        rw [e,f]
        refine ⟨?_,h.bit,same h ?_,hist⟩
        · exact congrArg (fun r => Function.update r k v) h.reg
        · simp only [eq,Option.map_some,At]
          exact ⟨b,w,inv,z⟩
      | test k =>
        obtain ⟨p,f,z⟩ := c.test busy op
        rw [e,f]
        refine ⟨h.reg,?_,same h ?_,hist⟩
        · exact congrArg (fun r => Function.update r k true) h.bit
        · simp only [eq,Option.map_some,At]
          exact ⟨b,w,inv,by rw [h.bit]; exact z _⟩

theorem single (h : Match c a t u s) (ev : Sched n)
    (e : a.event t = u.issue RAM.hardware d (command ev)) :
    Match c a (t+1) (u.respond RAM.hardware (a.event t))
      (execute (prog c) none false id t ev s) := by
  cases ev with
  | invoke i x =>
    cases x with
    | enqueue v => exact call h (.enqueue v) (i := i) e
    | dequeue => exact call h .dequeue (i := i) e
    | propose r =>
      change a.event t = .idle at e
      rw [e]
      simp only [execute,Bool.false_and,Bool.not_false,Bool.or_true,ite_true]
      exact idle h e
  | tick i => exact tick h e

def projected (d : Driver n Raw RawReply) (sch : Nat → Sched n) : Real n :=
  ⟨RAM.hardware,d, fun t => command (sch t)⟩

def states (c : Controller d) (sch : Nat → Sched n) :=
  config (prog c) none false id (initial 0 (fun _=>[])) sch

theorem sync (c : Controller d) (sch : Nat → Sched n) (t : Nat) :
    Match c (projected d sch) t ((projected d sch).config t) (states c sch t) := by
  induction t with
  | zero =>
    refine ⟨rfl,rfl,?_,⟨?_,?_⟩⟩
    · intro i
      change AtlasA.natListCode [n,0,i.val+1] = Frame.ready (i,0) ∧ (none : Option Nat) = none
      simp only [AtlasA.natListCode, List.map_cons,List.map_nil,numeral]
      exact ⟨rfl,trivial⟩
    · intro v hv; contradiction
    · rintro j ⟨k,lt,_⟩; omega
  | succ t ih => exact single ih (sch t) rfl

/- Apply the repository proof to the projection of the given schedule. -/
theorem solves : TCS3416 := by
  intro n hn
  obtain ⟨d,_,ok,⟨c⟩⟩ := waitFreeExactFIFO n hn
  refine ⟨prog c, fun sch => ?_⟩
  let a := projected d sch
  have safety : ∀ t, a.Linearizable t := (ok a.schedule).1
  have progress : a.WaitFree := (ok a.schedule).2
  constructor
  · intro t
    exact (sync c sch t).record.linear (by omega) (safety t)
  intro t i birth pending inf
  have g : At c a i (a.localAt t i) ((states c sch t).priv i) (some birth) := by
    rw [← pending]
    exact (sync c sch t).thread i
  cases eq : (a.localAt t i).busy with
  | none => simp [At,eq] at g
  | some v =>
    obtain ⟨x,rs⟩ := v
    simp only [At,eq] at g
    obtain ⟨b,e,start,_⟩ := g
    cases e
    have steps : Execution.Continues a.schedule i := by
      intro m
      obtain ⟨l,le,f⟩ := inf m
      exact ⟨l,le,congrArg command f⟩
    obtain ⟨l,lt,y,fin⟩ := progress _ _ _ start steps
    let j := max t (l+1)
    have mem : a.Invoked j (i,(a.localAt t i).count) := ⟨_,by unfold j; omega,_,start⟩
    obtain ⟨v,hv,link⟩ := (sync c sch j).record.full _ mem
    obtain ⟨arg,h,_⟩ := link.start
    refine ⟨j,le_max_left ..,v,hv,(Execution.start_unique h start).1,?_⟩
    rw [(link.endAt l (Frame.result y)).mpr ⟨by unfold j; omega, _,fin,rfl⟩]
    rfl


end CommonTwoCheck

example : AtlasA.Shared.TCS3416 := CommonTwoCheck.solves

#print axioms TruthMines.CommonTwoQueue.waitFreeExactFIFO
#print axioms CommonTwoCheck.solves
```
