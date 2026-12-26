# Comparing the register conjecture with TCS-7337

The standalone proof below applies [`sharp`](Solution.lean) to prove [`AtlasA.Shared.TCS7337`](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Shared.lean#L59). The theorem `SetAgreementCheck.solved` has no hypotheses.

The direction matters. To derive the lower bound, take any program satisfying the reference hypotheses and restrict it to the following schedules. Start with one valid invocation for each of the $n$ processes in increasing order, then allow an arbitrary word of process ticks. No process observes another's invocation. The private word after invocation depends only on the process, its own proposal and the fixed parameters. All registers retain their original contents.

* `model` uses the full-bank inspection in `Protocol` for a single read, a local step or a return. A legal write sets one register. Forbidden or out-of-range actions stutter as in the reference machine. The simulation requires neither a bound on local storage nor a bound on the register words.
* `Tracks` relates the private words, the register bank, pending calls and returned words to the reference history. `realize` proves that every finite model schedule occurs after these invocations. `Tracks.solo` also handles the separate clock used for the solo extension in the reference formulation.
* `transfer` applies reference safety on the constructed schedule. Decoding the returned binary numerals is unambiguous by `bin_inj` and validity. The proof uses the reference solo extension from the **same reachable state** to establish obstruction freedom.

## Reproduction with Lean 4.35.0

From the repository root, use a fresh scratch directory for the [pinned TCS500 files](https://github.com/vaclavrozhon/TCS500/tree/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA). The single compatibility edit enables classical decidability locally at the unrelated hypergraph problem `TCS0946`. The reference machine and statement in `Shared.lean` are unchanged. No project dependency is added.

```sh
set -eu
d=.lake/agreement-check
files='Computation Circuits Finite Automata Logic Graphs Uniform Network Trees Streams More Transducers Models Languages Shared'
base=https://raw.githubusercontent.com/vaclavrozhon/TCS500/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA
mkdir -p "$d/GroupA"
for f in $files
do
  curl -fsSL --retry 3 "$base/$f.lean" -o "$d/GroupA/$f.lean"
done
sed -i '/^def TCS0946/i open scoped Classical in' "$d/GroupA/Finite.lean"
awk '/^```lean$/{inside=1; next} /^```$/{inside=0} inside' \
  TruthMines/Results/SetAgreement/external-check.md > "$d/BoundCheck.lean"
echo '8b2d5983810a7193187ad414aae50938b0f2c809002585018226067566788e5e  .lake/agreement-check/BoundCheck.lean' | sha256sum -c -
lake build TruthMines.Results.SetAgreement.Solution TruthMines.Results.SetAgreement.Protocol Mathlib.Data.Finset.Image Mathlib.Data.Nat.Bitwise \
  $(awk '/^import Mathlib/{print $2}' "$d"/GroupA/*.lean | sort -u)
export LEAN_PATH="$d:$(lake env printenv LEAN_PATH)"
for f in $files
do
  lean -R "$d" -o "$d/GroupA/$f.olean" "$d/GroupA/$f.lean"
done
lean -DautoImplicit=false -R "$d" "$d/BoundCheck.lean"
```

The external sources may emit warnings about deprecated imports. The last command prints only the three standard axioms for `SetAgreementCheck.solved`.

## Proof

```lean
import GroupA.Shared
import TruthMines.Results.SetAgreement.Solution
import TruthMines.Results.SetAgreement.Protocol
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Image

namespace SetAgreementCheck

open TruthMines.Results.SetAgreement AtlasA AtlasA.Shared

theorem bin_inj : Function.Injective bin := by
  intro x y he
  have h := congrArg List.reverse he
  simp only [bin, ← List.map_reverse, List.reverse_reverse] at h
  have len := congrArg List.length h
  simp only [List.length_map, List.length_range] at len
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < x.log2 + 1
  · have ly : i < y.log2 + 1 := by omega
    have e := congrArg (fun l : List Bool => l[i]?) h
    simpa [List.getElem?_eq_getElem, lt, ly] using e
  · have big (z : ℕ) (g : z.log2 + 1 ≤ i) : z.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide : 0 < 2) g))
    rw [big x (by omega), big y (by omega)]

variable {n k r : ℕ}

noncomputable def decode (hn : 0 < n) (v : Bits) : Fin n :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Function.invFun (fun i : Fin n => bin (i.val + 1)) v

theorem decode_bin (hn : 0 < n) (i : Fin n) : decode hn (bin (i.val+1)) = i := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  exact Function.leftInverse_invFun (f := fun j : Fin n => bin (j.val+1))
    (by intro a b e; exact Fin.ext (Nat.succ.inj (bin_inj e))) i

abbrev Node := Bits ⊕ Bits
abbrev Model (n r : ℕ) := Protocol (Fin n) (Fin r) Bits Node (Fin n)
abbrev World (n r : ℕ) := State (Fin n) (Fin r) Bits Node

def word (k : ℕ) (i d : Fin n) : Bits :=
  tuple [[false], natListCode [n,k,i.val+1], (Request.propose (d.val+1)).code]

noncomputable def model (k r : ℕ) (hn : 0 < n) (p : Program) (init : ℕ → Bits) :
    Model n r where
  initial a := init a.val
  start i d := .inl (word k i d)
  next
    | .inr v => .decided (decode hn v)
    | .inl w =>
      match p.next w with
      | .localStep h => .inspect (fun _ => .inl h)
      | .read a h => if g : a < r then
          .inspect (fun m => .inl (tuple [[true],h,m ⟨a,g⟩]))
        else .inspect (fun _ => .inl w)
      | .write a v h => if g : a < r then .write ⟨a,g⟩ v (.inl h)
        else .inspect (fun _ => .inl w)
      | .tas _ _ => .inspect (fun _ => .inl w)
      | .ret v _ => .inspect (fun _ => .inr v)

def value : Node → Option Bits
  | .inl _ => none
  | .inr v => some v

def Active (i : Fin n) (q : Node) (b : Option ℕ) (w : Bits) : Prop :=
  match q with
  | .inl u => b = some i.val ∧ w = u
  | .inr _ => b = none

structure Tracks (x : Fin n → Fin n) (c : World n r) (s : Sys n) : Prop where
  bank : ∀ a : Fin r, s.reg a.val = c.mem a
  pc : ∀ i, Active i (c.pc i) (s.pending i) (s.priv i)
  called : ∀ i : Fin n, ∃ d ∈ s.history, d.start = i.val
  log : ∀ d ∈ s.history, ∃ i : Fin n, d.start = i.val ∧
    d.arg = .propose ((x i).val+1) ∧ d.result.map Prod.snd = value (c.pc i)

variable {x : Fin n → Fin n} {c : World n r} {s : Sys n} {i : Fin n} {w : Bits}

theorem Tracks.advance (h : Tracks x c s) (e : c.pc i = .inl w) (u : Bits)
    {g : ℕ → Bits} {m : Fin r → Bits} (eq : ∀ a : Fin r, g a.val = m a) :
    Tracks x ⟨m, Function.update c.pc i (.inl u)⟩
      {s with priv := Function.update s.priv i u, reg := g} := by
  refine ⟨eq, ?_, h.called, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      have l := h.pc i
      rw [e] at l
      simpa [Active] using (show s.pending i = some i.val from l.1)
    · simpa [hj] using h.pc j
  · intro d hd
    obtain ⟨j, a, b, q⟩ := h.log d hd
    refine ⟨j,a,b,?_⟩
    by_cases hj : j = i
    · subst j; simpa [e, value] using q
    · simpa [hj] using q

theorem Tracks.returned (h : Tracks x c s) (t : ℕ) (i : Fin n) (v u : Bits) :
    Tracks x ⟨c.mem, Function.update c.pc i (.inr v)⟩
      {s with
        priv := Function.update s.priv i u, pending := Function.update s.pending i none,
        history := s.history.map fun d =>
          if d.start=i.val then {d with result:=some (t,v)} else d} := by
  refine ⟨h.bank, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j; simp [Active]
    · simpa [hj] using h.pc j
  · intro j
    obtain ⟨d,hd,a⟩ := h.called j
    exact ⟨_,List.mem_map_of_mem hd,by split <;> exact a⟩
  · intro d hd
    obtain ⟨c',hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨j, a, b, q⟩ := h.log c' hc
    refine ⟨j,?_⟩
    by_cases hj : j = i
    · subst j; simp [a,b,value]
    · have hne : j.val ≠ i.val := mt Fin.ext hj
      simp [a,b,hne,hj,q]

theorem Tracks.tick (h : Tracks x c s) (k : ℕ) (hn : 0 < n) (p : Program)
    (init : ℕ → Bits) (i : Fin n) (t : ℕ) :
    Tracks x ((model k r hn p init).tick c i)
      (execute p (some r) true x t (.tick i) s) := by
  have g := h.pc i
  cases eq : c.pc i with
  | inr v =>
    simp only [eq, Active] at g
    simpa [execute, g, Protocol.tick, eq, model] using h
  | inl w =>
    simp only [eq, Active] at g
    simp only [execute,g.1,g.2,Protocol.tick,eq,model,Option.elim]
    cases a : p.next w with
    | localStep u => exact h.advance eq u h.bank
    | ret v u => exact h.returned t i v u
    | tas _ _ => simpa [← eq] using h
    | read j v =>
      by_cases good : j < r
      · simp only [good, ↓reduceDIte, decide_true, ↓reduceIte]
        rw [h.bank ⟨j,good⟩]
        exact h.advance eq _ h.bank
      · simpa [good,← eq] using h
    | write j v u =>
      by_cases good : j < r
      · simp only [good, ↓reduceDIte, decide_true, ↓reduceIte]
        apply h.advance eq u
        intro a
        by_cases f : a = (⟨j,good⟩ : Fin r)
        · subst a; simp
        · have g : a.val ≠ j := fun z => f (Fin.ext z)
          simp [f,g,h.bank]
      · simpa [good,← eq] using h

structure Part (k : ℕ) (init : ℕ → Bits) (x : Fin n → Fin n) (t : ℕ) (s : Sys n) : Prop where
  bank : s.reg = init
  live : ∀ i : Fin n, i.val < t → s.pending i = some i.val ∧ s.priv i = word k i (x i)
  rest : ∀ i : Fin n, t ≤ i.val → s.pending i = none ∧ s.active i = false ∧
    s.priv i = natListCode [n,k,i.val+1]
  called : ∀ i : Fin n, i.val < t → ∃ d ∈ s.history, d.start = i.val
  log : ∀ d ∈ s.history, ∃ i : Fin n, d.start = i.val ∧
    d.arg = .propose ((x i).val+1) ∧ d.result = none

theorem Part.step {p : Program} {init : ℕ → Bits} (i : Fin n) (r : ℕ)
    (h : Part k init x i.val s) :
    Part k init x (i.val+1)
      (execute p (some r) true x i.val (.invoke i (.propose ((x i).val+1))) s) := by
  obtain ⟨u,v,b⟩ := h.rest i le_rfl
  simp only [execute,u,v,b,Option.isSome_none,Bool.not_false, Bool.true_and,
    decide_true, Bool.false_or]
  refine ⟨h.bank,?_,?_,?_,?_⟩
  · intro j f
    by_cases hj : j = i
    · subst j; simp [word]
    · have hlt : j.val < i.val := by omega
      simpa [hj] using h.live j hlt
  · intro j f
    have ne : j ≠ i := by omega
    simpa [ne] using h.rest j (by omega)
  · intro j f
    by_cases hj : j = i
    · subst j; exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
    · obtain ⟨d,hz,hv⟩ := h.called j (by omega)
      exact ⟨d,List.mem_append_left _ hz,hv⟩
  · intro d hd
    rcases List.mem_append.mp hd with old|new
    · exact h.log d old
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨i,rfl,rfl,rfl⟩

theorem init_tracks (k r : ℕ) (hn : 0 < n) (p : Program) (init : ℕ → Bits)
    (x : Fin n → Fin n) :
    ∃ sched, Tracks x ((model k r hn p init).init x)
      (config p (some r) true x (initial k init) sched n) := by
  let sched (t : ℕ) : Sched n :=
    if e : t < n then .invoke ⟨t,e⟩ (.propose ((x ⟨t,e⟩).val+1))
    else .tick ⟨0,hn⟩
  have inv (t : ℕ) (ht : t ≤ n) :
      Part k init x t (config p (some r) true x (initial k init) sched t) := by
    induction t with
    | zero =>
      refine ⟨rfl,?_,?_,?_,?_⟩
      · exact fun _ e => False.elim (Nat.not_lt_zero _ e)
      · exact fun _ _ => ⟨rfl,rfl,rfl⟩
      · exact fun _ e => False.elim (Nat.not_lt_zero _ e)
      · simp [config,Shared.initial]
    | succ t ih =>
      rw [config, show sched t = .invoke (⟨t,ht⟩ : Fin n)
        (.propose ((x ⟨t,ht⟩).val+1)) from dite_eq_left ht]
      exact (ih (Nat.le_of_succ_le ht)).step (⟨t,ht⟩ : Fin n) r
  have g := inv n le_rfl
  refine ⟨sched,fun a => congrFun g.bank a.val,
    fun i => g.live i i.isLt,fun i => g.called i i.isLt,?_⟩
  intro d h
  obtain ⟨i,t,e,b⟩ := g.log d h
  exact ⟨i,t,e,by rw [b]; rfl⟩

theorem config_same (p : Program) (r : ℕ) {u v : ℕ → Sched n} {t : ℕ}
    (h : ∀ j < t, u j = v j) :
    config p (some r) true x s u t = config p (some r) true x s v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [config,config,h t (Nat.lt_succ_self _),ih (fun j e => h j (by omega))]

theorem realize (k r : ℕ) (hn : 0 < n) (p : Program) (init : ℕ → Bits)
    (x : Fin n → Fin n) (w : List (Fin n)) :
    let M := model k r hn p init
    ∃ sched t, Tracks x (M.run (M.init x) w)
      (config p (some r) true x (Shared.initial k init) sched t) := by
  dsimp only
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨sched,h⟩ := init_tracks k r hn p init x
    exact ⟨sched,n,h⟩
  | append_singleton w i ih =>
    obtain ⟨sched,t,h⟩ := ih
    let u j := if j = t then Sched.tick i else sched j
    have e : ∀ j < t, u j = sched j := fun j hl => ite_eq_right (Nat.ne_of_lt hl)
    refine ⟨u,t+1,?_⟩
    rw [Protocol.run_append,config,config_same p r e,show u t = Sched.tick i from ite_eq_left rfl]
    exact h.tick k hn p init i t

theorem Tracks.solo (h : Tracks x c s) (k : ℕ) (hn : 0 < n) (p : Program)
    (init : ℕ → Bits) (i : Fin n) (f : ℕ) :
    Tracks x ((model k r hn p init).run c (List.replicate f i))
      (config p (some r) true x s (fun _ => .tick i) f) := by
  induction f with
  | zero => exact h
  | succ f ih =>
    rw [List.replicate_succ',Protocol.run_append,config]
    exact ih.tick k hn p init i f

theorem has_result (h : Tracks x c s) (k : ℕ) (hn : 0 < n) (p : Program)
    (init : ℕ → Bits) {d : Fin n} (hd : (model k r hn p init).Has c d) :
    ∃ v ∈ s.history.filterMap (fun z => z.result.map Prod.snd), decode hn v = d := by
  obtain ⟨i,hi⟩ := hd
  cases eq : c.pc i with
  | inl w =>
    simp only [eq, model] at hi
    split at hi <;> first | contradiction | (split at hi <;> contradiction)
  | inr v =>
    obtain ⟨z,hz,b⟩ := h.called i
    obtain ⟨j,hj,_,hv⟩ := h.log z hz
    obtain rfl : j = i := Fin.ext (hj.symm.trans b)
    refine ⟨v,List.mem_filterMap.mpr ⟨z,hz,?_⟩,?_⟩
    · simpa [eq,value] using hv
    · simpa [eq,model] using hi

theorem from_finished (h : Tracks x c s) (e : finished s i.val) :
    ∃ v, c.pc i = .inr v := by
  obtain ⟨d,hd,a,g⟩ := e
  obtain ⟨j,b,_,v⟩ := h.log d hd
  obtain rfl : j = i := Fin.ext (b.symm.trans a)
  cases eq : c.pc j with
  | inr w => exact ⟨w,rfl⟩
  | inl w =>
    cases t : d.result <;> simp [eq,t,value] at v g


theorem transfer (bound : Sharp) : AtlasA.Shared.TCS7337 := by
  intro n k r hk hn p init corr
  have pos : 0 < n := by omega
  apply bound hk hn (model k r pos p init)
  · intro x w
    obtain ⟨sched,t,h⟩ := realize k r pos p init x w
    obtain ⟨⟨size,valid⟩,_⟩ := corr x sched t
    refine ⟨_,(Finset.card_image_le (f := decode pos)).trans size,?_⟩
    intro d hd
    obtain ⟨v,hv,rfl⟩ := has_result h k pos p init hd
    refine ⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv),?_⟩
    obtain ⟨z,hz,j,eq,rfl⟩ := valid v hv
    obtain ⟨i,_,a,_⟩ := h.log z hz
    rw [a] at eq
    cases eq
    exact ⟨i,(decode_bin pos (x i)).symm⟩
  · intro c hc i
    obtain ⟨x,w,rfl⟩ := hc
    obtain ⟨sched,t,h⟩ := realize k r pos p init x w
    let M := model k r pos p init
    cases eq : (M.run (M.init x) w).pc i with
    | inr v =>
      refine ⟨0,decode pos v,?_⟩
      change M.next ((M.run (M.init x) w).pc i) = _
      rw [eq]; rfl
    | inl u =>
      have g := h.pc i
      rw [eq] at g
      obtain ⟨f,hf⟩ := (corr x sched t).2 i i.val g.1
      obtain ⟨v,hv⟩ := from_finished (h.solo k pos p init i f) hf
      refine ⟨f,decode pos v,?_⟩
      rw [hv]; rfl

theorem solved : AtlasA.Shared.TCS7337 := transfer TruthMines.Results.SetAgreement.sharp

end SetAgreementCheck

#print axioms SetAgreementCheck.solved

```
