-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Select
public import TruthMines.Results.OneQuery.Counting

/-!
# Signed zero-error events and simultaneous recovery

Try all bit positions and both reported answers on a shared tape. Failure
to certify the whole row leaves one fixed position without a record.
Every successful tape at that position then solves every target at once.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

/-- The signed event concerns one possible output on a fixed tape.
Nonfailure always determines the true answer. -/
structure Trial (A : Oracle) (R : Shape) {X : Shape} (L : Lang X) where
  claim : Lang (X ⊗ₛ R ⊗ₛ .bit)
  one : One A _ claim
  trueBit : ∀ n x r b, claim n (x,r,b) → (b ↔ L n x)
  works : ∀ n x, Rare 16 (fun r : El R n => ¬∃ b : Prop, claim n (x,r,b))

def ZeroOne (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ R, Fair R ∧ Nonempty (Trial A R L)

def AllTrials (A : Oracle) :=
  ∀ {X : Shape} {L : Lang X}, PH A X L → ZeroOne A X L

def misses {X R : Shape} (K : Lang X) (S : Lang (R ⊗ₛ X)) (n : ℕ) (r : El R n) :=
  ∃ x, K n x ∧ ¬S n (r,x)

structure Row (A : Oracle) (R : Shape) {p : Bound} (β : Lang (.idx p))
    {X : Shape} (K : Lang X) where
  valid : Lang (bits p)
  short : NP A _ valid
  correct : ∀ n a, valid n a → a = β n
  test : Lang (R ⊗ₛ X)
  fast : P A _ test
  checked : ∀ n r x, test n (r,x) → K n x
  works : ∀ n, (¬∃ a, valid n a) → Rare 16 (misses K test n)

variable {R : Shape} {K : Lang X} {β : Lang (.idx p)}

def mark (s q e : Lang Y) : Lang Y :=
  fun n y => (¬s n y ∧ q n y) ∨ (s n y ∧ e n y)

theorem make_row (H : TwoToOne A) (hk : NP A X K) (t : Trial A R β) :
    Nonempty (Row A R β K) := by
  obtain ⟨s,q,hs,hq,e⟩ := t.one
  obtain ⟨d⟩ := decoder H hq hk
  let D := Shape.idx p ⊗ₛ R ⊗ₛ .bit
  let M := mark s q d.refute
  have hM : NP A D M := (hs.neg.np.both hq).either (hs.np.both d.short)
  have good (n) (u : El D n) (h : M n u) : t.claim n u := by
    rw [e]
    rcases h with ⟨a,b⟩ | ⟨a,b⟩
    · exact iff_of_false a (not_not_intro b)
    · exact iff_of_true a (d.sound n u b)
  let B : Lang (.idx p ⊗ₛ .bit) := fun n z => ∃ r, M n (z.1,r,z.2)
  have hB : NP A _ B := (hM.comp (X := (.idx p ⊗ₛ .bit) ⊗ₛ R)
    (.pair (.fst (.fst .arg)) (.pair (.snd .arg) (.snd (.fst .arg))))).ex
  let V : Lang (bits p) := fun n a => ∀ i, B n (i,a i)
  have hV : NP A _ V := (hB.comp (X := bits p ⊗ₛ .idx p)
    (.pair (.snd .arg) (.get (.fst .arg) (.snd .arg)))).all
  let S : Lang (R ⊗ₛ X) := fun n z => ∃ i : Ix p n,
    d.useOn n ((i,z.1,True),z.2) ∨ d.useOn n ((i,z.1,False),z.2)
  have probe (b : Prop) : P A ((R ⊗ₛ X) ⊗ₛ .idx p)
      (fun n z => d.useOn n ((z.2,z.1.1,b),z.1.2)) :=
    d.fast.comp (.pair (.pair (.snd .arg) (.pair (.fst (.fst .arg)) (.lit b)))
      (.snd (.fst .arg)))
  have hS : P A _ S := .any ((probe True).either (probe False))
  refine ⟨V,hV,?_,S,hS,?_,?_⟩
  · intro n a hv
    funext i
    obtain ⟨r,z⟩ := hv i
    exact propext (t.trueBit n i r _ (good n (i,r,a i) z))
  · rintro n r x ⟨i,y⟩
    exact y.elim (d.checked n _ x) (d.checked n _ x)
  · intro n hv
    have missing : ∃ i, ¬ B n (i,β n i) := by
      by_contra! g
      exact hv ⟨β n,g⟩
    obtain ⟨i,hi⟩ := missing
    refine (t.works n i).mono ?_
    rintro r ⟨x,hx,fail⟩ ⟨b,g⟩
    have hb : b = β n i := propext (t.trueBit n i r b g)
    subst b
    let u : El D n := (i,r,β n i)
    have nom : ¬ M n u := fun z => hi ⟨r,z⟩
    have yes := (e n u).mp g
    have ng : ¬q n u := fun z => nom (.inl ⟨fun j => (yes.mp j) z,z⟩)
    have nr : ¬d.refute n u := fun z => nom (.inr ⟨yes.mpr ng,z⟩)
    have w := (d.exactOn n u ng nr x).mpr hx
    apply fail
    refine ⟨i,?_⟩
    change d.useOn n ((i,r,β n i),x) at w
    by_cases a : β n i
    · exact .inl (by simpa only [a] using w)
    · exact .inr (by simpa only [a] using w)

/-- On the first set of scales the negative verifier is complete.
On its complement a tape usually works simultaneously for all inputs. -/
structure Alternative (A : Oracle) (R : Shape) {X : Shape} (K : Lang X) where
  ready : Lang .unit
  flag : NP A _ ready
  no : Lang X
  short : NP A _ no
  sound : ∀ n x, no n x → ¬K n x
  complete : ∀ n, ready n () → ∀ x, ¬K n x → no n x
  test : Lang (R ⊗ₛ X)
  fast : P A _ test
  checked : ∀ n r x, test n (r,x) → K n x
  works : ∀ n, ¬ ready n () → Rare 16 (misses K test n)

theorem alternative (H : TwoToOne A) (hk : NP A X K)
    (trials : AllTrials A) :
    ∃ R, Fair R ∧ Nonempty (Alternative A R K) := by
  obtain ⟨d⟩ := decoder H hk hk
  have ph : PH A X (gap K d.refute) := hk.ph.neg.both d.short.ph.neg
  obtain ⟨β,hβ,f⟩ := ph.flag
  obtain ⟨R,hR,⟨t⟩⟩ := trials hβ
  obtain ⟨z⟩ := make_row H hk t
  let B := choiceShape X
  let U := bits B.width
  let E : Lang .unit := fun n _ => ∃ a, z.valid n a
  have hE : NP A _ E := (z.short.pull (X := .unit)).ex
  let N : Lang X := fun n x => ∃ a : El U n, z.valid n a ∧
    let y := unpack B n a
    (y.1 ∧ ¬d.useOn n (y.2,x)) ∨ (¬y.1 ∧ d.refute n x)
  have parse : Poly A (X ⊗ₛ U) B (fun n u => unpack B n u.2) := .decode B (.snd .arg)
  have hN : NP A X N := by
    have l := (parse.fst.both (d.fast.comp (.pair parse.snd (.fst .arg))).neg).np
    have r := parse.fst.neg.np.both d.short.lift
    exact (z.short.pull.both (l.either r)).ex
  refine ⟨R,hR,⟨E,hE,N,hN,?_,?_,z.test,z.fast,z.checked,z.works⟩⟩
  · rintro n x ⟨a,ha,w⟩ hx
    rw [z.correct n a ha] at w
    rcases w with ⟨b,v⟩ | ⟨_,v⟩
    · rcases f n with ⟨_,u,j⟩ | ⟨k,_⟩
      · exact v ((d.exactOn n _ u j x).mpr hx)
      · exact k b
    · exact d.sound n x v hx
  · rintro n ⟨a,ha⟩ x hx
    refine ⟨a,ha,?_⟩
    rw [z.correct n a ha]
    rcases f n with ⟨b,_⟩ | ⟨b,w⟩
    · exact .inl ⟨b,fun v => hx (d.checked n _ x v)⟩
    · exact .inr ⟨b,byContradiction (fun r => w ⟨x,hx,r⟩)⟩

end
end TruthMines.Results.OneQuery
