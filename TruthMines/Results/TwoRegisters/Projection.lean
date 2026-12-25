module

public import TruthMines.Results.TwoRegisters.Stamp

/-!
# Where to place the atomic scan

Keep each write. Keep the middle read of a scan if the scanning process
will perform a successful final check on its next turn. All other steps
become idle. The lookahead here constructs a witness schedule for a
given trace. The read/write algorithm itself uses only its local state.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters.Trace

variable {V S D : Type} (E : Trace V S D) {t : ℕ} {i : Name} {a : Word V}

/-- The next turn exists and reads the specified stamp if reading left. -/
def Checks (i : Name) (t : ℕ) (s : Stamp) : Prop :=
  ∃ u ≥ t, E.schedule u = some i ∧ (∀ v, t ≤ v → v < u → E.schedule v ≠ some i) ∧
    (E.mem u .left).stamp = s

variable {E}

theorem checks_now (hs : E.schedule t = some i) (s : Stamp) :
    E.Checks i t s ↔ (E.mem t .left).stamp = s := by
  constructor
  · rintro ⟨u,hu,_,hn,e⟩
    have eq : u = t := by
      by_contra ne
      exact hn t le_rfl (by omega) hs
    exact eq ▸ e
  exact fun e => ⟨t,le_rfl,hs,fun v hv hw => by omega,e⟩

theorem checks_later (hs : E.schedule t ≠ some i) : E.Checks i (t+1) = E.Checks i t := by
  funext s
  apply propext
  constructor
  · rintro ⟨u,hu,he,hn,e⟩
    refine ⟨u,by omega,he,fun v hv hw => ?_,e⟩
    by_cases g : v = t
    · exact g.symm ▸ hs
    exact hn v (by omega) hw
  rintro ⟨u,hu,he,hn,e⟩
  have ne : u ≠ t := fun g => hs (g ▸ he)
  exact ⟨u,by omega,he,fun v hv => hn v (by omega),e⟩

theorem snapshot (p : (E.thread i t).phase = .one a) (ok : E.Checks i (t+1) a.stamp) :
    pair a (E.mem t .right) = (fun j => (E.mem t j).data) := by
  obtain ⟨s,hs,eq⟩ := sampled p
  obtain ⟨u,hu,_,_,e⟩ := ok
  have he := stable hs (show t ≤ u by omega) (e.trans (congrArg Word.stamp eq.symm))
  funext j
  cases j
  · exact congrArg Word.data (eq.symm.trans he.symm)
  rfl

variable (E)

open scoped Classical in
noncomputable def select (i : Name) (t : ℕ) : Option Name :=
  match E.cmd i t with
  | .done _ => none
  | .post .. => some i
  | .scan _ =>
    match (E.thread i t).phase with
    | .one a => if E.Checks i (t+1) a.stamp then some i else none
    | _ => none

noncomputable def projected (t : ℕ) : Option Name :=
  (E.schedule t).bind fun i => E.select i t

open scoped Classical in
/-- Between a retained middle read and its check, the abstract process
has already gone on to the scan's continuation. -/
noncomputable def view (i : Name) (t : ℕ) : S :=
  match E.cmd i t with
  | .scan k =>
    match (E.thread i t).phase with
    | .both a b => if E.Checks i t a.stamp then k (pair a b) else (E.thread i t).code
    | _ => (E.thread i t).code
  | _ => (E.thread i t).code

noncomputable def shadow (t : ℕ) : State V S :=
  ⟨fun j => (E.mem t j).data,fun i => E.view i t⟩

variable {E}

theorem sub (h : E.projected t = some i) : E.schedule t = some i := by
  unfold projected at h
  cases hs : E.schedule t with
  | none => simp [hs] at h
  | some l =>
    simp only [hs,Option.bind_some,select] at h
    split at h
    · contradiction
    · exact h
    split at h <;> try contradiction
    split at h
    · exact h
    contradiction

theorem view_rest (hs : E.schedule t ≠ some i) : E.view i (t+1) = E.view i t := by
  classical
  simp only [view,cmd,still hs]
  cases E.machine.next i (E.thread i t).code <;> cases (E.thread i t).phase <;> try rfl
  have same (s : Stamp) : E.Checks i (t+1) s ↔ E.Checks i t s :=
    iff_of_eq (congrFun (checks_later hs) s)
  simp only
  exact if_congr (same _) rfl rfl

theorem view_done {d : D} (h : E.cmd i t = .done d) :
    E.machine.next i ((E.shadow t).pc i) = .done d := by
  simp only [shadow,view,h]
  exact h

theorem active (h : E.projected t = some i) (d : D) :
    E.machine.next i ((E.shadow t).pc i) ≠ .done d := by
  have hs := sub h
  simp only [projected,hs,Option.bind_some,select] at h
  simp only [shadow,view]
  cases op : E.cmd i t with
  | done _ => simp [op] at h
  | post _ _ _ =>
    change E.cmd i t ≠ _
    simp [op]
  | scan k =>
    rw [op] at h
    cases ph : (E.thread i t).phase <;> simp only [ph] at h
    · contradiction
    · change E.cmd i t ≠ _
      simp [op]
    contradiction

end TruthMines.Results.TwoRegisters.Trace
