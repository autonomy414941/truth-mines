module

public import TruthMines.Results.TwoRegisters.Origin
public import Mathlib.Data.Fintype.EquivFin

/-!
# Consequences of three distinct decisions

In every round up to and including the earliest decision round we must
have three distinct ordinary exit estimates. Q always keeps its value.
Consequently P cannot copy Q, and R cannot copy either of them.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters.Exec

variable {D : Type} [Inhabited D] {E : Exec D} {t u r : ℕ} {i j : Name}

structure Round (E : Exec D) (r : ℕ) where
  time : Name → ℕ
  normal : ∀ i, E.Normal i (time i)
  number : ∀ i, E.rd i (time i) = r
  distinct : Function.Injective (fun i => E.val i (time i + 1))

theorem has_round (all : ∀ i, E.op i t = .stopped)
    (diff : Function.Injective (fun i => E.val i t)) (hr : 0 < r)
    (gt : ∀ i, r < E.rd i t) : Nonempty (E.Round r) := by
  choose f w a b c using fun i => origin (all i) hr (gt i)
  have inj : Function.Injective f := by
    intro i j e
    have eq : w i = w j :=
      (a i).unique (e.symm ▸ a j) ((b i).trans (e.symm ▸ (b j).symm))
    apply diff
    change E.val i t = E.val j t
    rw [← c i,← c j,e,eq]
  choose g hg using Finite.surjective_of_injective inj
  have ha (j : Name) : E.Normal j (w (g j)) := by
    have h := a (g j)
    rwa [hg j] at h
  have hb (j : Name) : E.rd j (w (g j)) = r := by
    have h := b (g j)
    rwa [hg j] at h
  have hc (j : Name) : E.val j (w (g j)+1) = E.val (g j) t := by
    have h := c (g j)
    rwa [hg j] at h
  refine ⟨⟨fun j => w (g j),ha,hb,?_⟩⟩
  intro i j e
  have h : g i = g j := diff ((hc i).symm.trans (e.trans (hc j)))
  exact (hg i).symm.trans ((congrArg f h).trans (hg j))

namespace Round

variable (F : E.Round r)

include F

theorem positive : 0 < r := (F.number .red) ▸ E.pos .red (F.time .red)

theorem before (h : E.rd i t ≤ r) : t ≤ F.time i := by
  by_contra! e
  have := E.mono i (show F.time i + 1 ≤ t from e)
  have := (F.normal i).inc
  have := F.number i
  omega

theorem earlier (h : E.rd i t = r) (ne : E.op i t ≠ .readL) : t < F.time i :=
  lt_of_le_of_ne (F.before h.le) fun e => ne (e.symm ▸ (F.normal i).2.1)

theorem live (h : E.rd i t ≤ r) : E.op i t ≠ .stopped := by
  intro he
  have g := stopped he (F.before h)
  rw [(F.normal i).2.1] at g
  contradiction

theorem entry (h : E.rd i t = r) : E.val i t = E.val i (F.time i) :=
  val_eq (h.trans (F.number i).symm)

theorem message {s : Slot} (h : (E.mem t s).tag = r) :
    (E.mem t s).val = E.val (E.mem t s).owner (F.time (E.mem t s).owner) := by
  obtain ⟨u,_,_,he,hv⟩ := source (h.symm ▸ F.positive : 0 < (E.mem t s).tag)
  exact hv.symm.trans (F.entry (he.trans h))

theorem buffer (h : (E.buf i t).tag = r) :
    (E.buf i t).val = E.val (E.buf i t).owner (F.time (E.buf i t).owner) := by
  obtain ⟨u,_,e⟩ := saved (h.symm ▸ F.positive : 0 < (E.buf i t).tag)
  rw [e]
  exact F.message (e ▸ h)

theorem keeps (i : Name)
    (prior : ∀ j, Copies r i j → E.val j (F.time j + 1) = E.val j (F.time j)) :
    E.val i (F.time i + 1) = E.val i (F.time i) ∧
    ¬Copies r i (E.mem (F.time i) .left).owner ∧
    ((E.buf i (F.time i)).tag = r → ¬Copies r i (E.buf i (F.time i)).owner) := by
  have h := F.normal i
  have no (m : Message D) (e : m.val = E.val m.owner (F.time m.owner))
      (cp : Copies r i m.owner) (eq : E.val i (F.time i+1) = m.val) : False := by
    have hi : i = m.owner := F.distinct (eq.trans (e.trans (prior _ cp).symm))
    rcases cp with ⟨a,b⟩|⟨_,ne⟩
    · exact (roles r).1 (a.symm.trans (hi.trans b))
    exact ne hi.symm
  have hn := F.number i
  have hm := (h.2.2 .left).trans hn
  have hv := h.value
  unfold choice Accept at hv
  change E.rd i (F.time i) = r at hn
  unfold rd at hn
  rw [hn] at hv
  split at hv
  · rename_i e; exact (no _ (F.message hm) e.2 hv).elim
  rename_i a
  split at hv
  · rename_i e; exact (no _ (F.buffer e.1) e.2 hv).elim
  rename_i b
  exact ⟨hv,fun cp => a ⟨hm,cp⟩,fun ht cp => b ⟨ht,cp⟩⟩

theorem no_copy (i : Name) :
    ¬Copies r i (E.mem (F.time i) .left).owner ∧
    ((E.buf i (F.time i)).tag = r → ¬Copies r i (E.buf i (F.time i)).owner) := by
  obtain ⟨pq,pr,qr,all⟩ := roles r
  have q := (F.keeps (Q r) (by
    rintro j (⟨e,_⟩ | ⟨e,_⟩)
    · exact (pq e.symm).elim
    exact (qr e).elim)).1
  have p := (F.keeps (P r) (by
    rintro j (⟨_,rfl⟩ | ⟨e,_⟩)
    · exact q
    exact (pr e).elim)).1
  apply (F.keeps i _).2
  rintro j (⟨_,e⟩|⟨_,_⟩)
  · exact e.symm ▸ q
  rename_i hi ne
  rcases all j with e|e|e
  · exact e.symm ▸ p
  · exact e.symm ▸ q
  exact (ne (e.trans hi.symm)).elim

end Round

end TruthMines.Results.TwoRegisters.Exec
