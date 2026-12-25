module

public import TruthMines.Results.StrictStability.Scale
public import Mathlib.Data.Fintype.Pi

/-! A finite alphabet for comparing two tapes indexed by valuations.
One extra sign channel per possible letter records the tape, without
fixing an orientation at any level. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

/-- A reading on one side of the comparison. The auxiliary readings use
the four slopes 1, 2, 4 and 8. -/
structure Face (L : Type) where
  sign : Bool
  label : L
  mix : Fin 4 → Option L → Bool

abbrev Lane (L : Type) := Option (Fin 4) × Option L

def slope (r : Option (Fin 4)) : ℕ := r.elim 0 (fun j => 2^j.val)

variable {L : Type} [DecidableEq L]

def selectorBit (l : L) (z : Option L) : Bool := decide (some l = z)

def Face.mask (x : Face L) (z : Option L) := x.sign ^^ selectorBit x.label z

def Face.out (x : Face L) (k : Lane L) :=
  k.1.elim (x.mask k.2) (fun r => x.mix r k.2)

def Face.guard (x y : Face L) : Prop :=
  ∀ r z, x.mix r z = x.mask z ∨ y.mix 3 none = y.sign

def Face.changed (x : Face L) (r : Fin 4) : Prop := x.mix r none ≠ x.sign

def levelTest (x y : Face L) (r s : Fin 4) : Prop := x.changed r ∧ y.changed s

def Feed (u v : ℕ → Z) (x : ℕ → Face L) :=
  ∀ k : Lane L, ∃ A : Clock,
    Reads A (fun t => u t + (slope k.1 : Z)*v t) (fun t => (x t).out k)

variable {u v : ℕ → Z} {x y : ℕ → Face L}
  {A B : Clock} {j i t : ℕ} {e f : Bool}

theorem Feed.plain (h : Feed u v x) (z : Option L) :
    ∃ P : Clock, Reads P u (fun t => (x t).mask z) := by
  simpa [Face.out,slope] using h (none,z)

theorem Feed.raw (h : Feed u v x) :
    ∃ P : Clock, Reads P u (fun t => (x t).sign) := by
  simpa [Face.mask,selectorBit] using h.plain none

theorem Feed.mixed (h : Feed u v x) (r : Fin 4) (z : Option L) :
    ∃ P : Clock, Reads P (fun t => u t + 2^r.val*v t) (fun t => (x t).mix r z) := by
  simpa [Face.out,slope] using h (some r,z)

/-- Conclusions about the unmixed readings do not require any assumptions
on the origin of a guessed channel. -/
theorem mask_sync (g : Grid u v) (hx : Feed u v x) (hy : Feed v u y)
    (test : ∀ t, 0 < t → (x t).guard (y t))
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign))
    (z : Option L) :
    ∃ P : Clock, P.origin=A.origin ∧ Reads P u (fun t => (x t).mask z) := by
  obtain ⟨P,hp⟩ := hx.plain z
  obtain ⟨D,hd⟩ := hy.mixed 3 none
  obtain ⟨C,hc⟩ := hx.mixed 0 z
  obtain ⟨E,he⟩ := hx.mixed 0 none
  have h₁ := probe (s := (2:Z)^(0 : Fin 4).val) (by norm_num) g.symm hb hp hd hc
    (fun t ht => (test t ht 0 z).symm)
  have h₂ := probe (s := (2:Z)^(0 : Fin 4).val) (by norm_num) g.symm hb ha hd he
    (fun t ht => by simpa [Face.mask,selectorBit] using (test t ht 0 none).symm)
  have ho := congrArg Clock.origin (h₁.symm.trans h₂)
  simp only [translate, add_right_inj] at ho
  exact ⟨P,mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:Z)≠0)) ho,hp⟩

theorem mix_sync (g : Grid u v) (hx : Feed u v x) (hy : Feed v u y)
    (test : ∀ t, 0 < t → (x t).guard (y t))
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign))
    (r : Fin 4) :
    Reads (translate A (2^r.val * B.origin)) (fun t => u t + 2^r.val*v t)
      (fun t => (x t).mix r none) := by
  obtain ⟨D,hd⟩ := hy.mixed 3 none
  obtain ⟨C,hc⟩ := hx.mixed r none
  have he := probe (s := (2:Z)^(3 : Fin 4).val)
    (pow_ne_zero _ (by norm_num)) g ha hb hc hd
    (fun t ht => by simpa [Face.mask,selectorBit] using test t ht r none)
  rwa [←he]

/-- Tape contents, with an auxiliary reference orientation. -/
structure Tape (A : Clock) (u : ℕ → Z) (x : ℕ → Face L) (a : ℕ → L) : Prop where
  raw : Reads A u (fun t => (x t).sign)
  atLevel ⦃t j : ℕ⦄ (ht : 0 < t) (hj : Level j (u t-A.origin)) : (x t).label = a j

theorem Grid.levels (g : Grid u v) (A B : Clock) (i j : ℕ) :
    ∃ t, 0 < t ∧ Level i (u t-A.origin) ∧ Level j (v t-B.origin) := by
  obtain ⟨t,ht,hu,hv⟩ := g (i+j+1) (A.origin+2^i) (B.origin+2^j)
  refine ⟨t,ht,?_,?_⟩
  · simpa [Level,Near, sub_add_eq_sub_sub] using hu.lower (show i+1 ≤ i+j+1 by omega)
  · simpa [Level,Near, sub_add_eq_sub_sub] using hv.lower (show j+1 ≤ i+j+1 by omega)

theorem get_tape (g : Grid u v) (hx : Feed u v x) (hy : Feed v u y)
    (guard : ∀ t, 0 < t → (x t).guard (y t))
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign)) :
    ∃ a : ℕ → L, Tape A u x a := by
  choose t ht hu hv using fun i => g.levels A B i 0
  refine ⟨fun i => (x (t i)).label,ha,?_⟩
  intro m i hm hi
  let z := some (x (t i)).label
  obtain ⟨P,hp,h⟩ := mask_sync g hx hy guard ha hb z
  have he (n : ℕ) (hn : 0 < n) (hl : Level i (u n-A.origin)) :
      selectorBit (x n).label z = (A.bit i ^^ P.bit i) := by
    obtain ⟨e,he⟩ := hl.dir
    have hh := h n hn (j := i) (e := e) (by rw [hp]; exact he)
    unfold Face.mask at hh
    change ((x n).sign ^^ selectorBit (x n).label z) = _ at hh
    rw [show (x n).sign = _ from ha n hn he] at hh
    revert hh
    generalize selectorBit (x n).label z = b
    cases b <;> cases e <;> cases A.bit i <;> cases P.bit i <;> decide
  have h' := (he m hm hi).trans (he (t i) (ht i) (hu i)).symm
  simpa [selectorBit,z] using h'

/-- The synchronized shift readings at nonexceptional coordinates. -/
def Link (A B : Clock) (u v : ℕ → Z) (x : ℕ → Face L) : Prop :=
  ∀ r : Fin 4, Reads (translate A (2^r.val*B.origin)) (fun t => u t + 2^r.val*v t)
    (fun t => (x t).mix r none)

omit [DecidableEq L]

theorem Link.atOffset (h : Link A B u v x) (r : Fin 4) (ht : 0 < t)
    (hd : Dir j e ((u t-A.origin)+2^r.val*(v t-B.origin))) :
    (x t).mix r none = (A.bit j ^^ e) := by
  apply h r t ht (j := j) (e := e)
  unfold translate
  convert hd using 1
  ring

theorem Link.flip (h : Link A B u v x) (ha : Reads A u (fun t => (x t).sign))
    (ht : 0 < t) (hu : Level i (u t-A.origin)) (hv : Level j (v t-B.origin))
    (r : Fin 4) (hij : i+1 = j+r.val) : (x t).changed r := by
  obtain ⟨e,he⟩ := hu.dir
  obtain ⟨f,hf⟩ := hv.dir
  unfold Face.changed
  rw [h.atOffset r ht (he.flip hf _ hij),show (x t).sign = _ from ha t ht he]
  cases e <;> cases A.bit i <;> decide

theorem Link.same (h : Link A B u v x) (ha : Reads A u (fun t => (x t).sign))
    (ht : 0 < t) (hu : Level i (u t-A.origin)) (hv : Level j (v t-B.origin))
    (r : Fin 4) (hij : i+2 ≤ j+r.val) : (x t).mix r none = (x t).sign := by
  obtain ⟨e,he⟩ := hu.dir
  obtain ⟨f,hf⟩ := hv.dir
  rw [h.atOffset r ht (he.steady hf _ hij),show (x t).sign = _ from ha t ht he]

theorem test_iff (hx : Link A B u v x) (hy : Link B A v u y)
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign))
    (ht : 0 < t) (hu : Level i (u t-A.origin)) (hv : Level j (v t-B.origin))
    (r s : Fin 4) (hrs : r.val+s.val=2) :
    levelTest (x t) (y t) r s ↔ i+1=j+r.val := by
  constructor
  · rintro ⟨h₁,h₂⟩
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact h₁ (hx.same ha ht hu hv r (by omega))
    · exact h₂ (hy.same hb ht hv hu s (by omega))
  · exact fun h => ⟨hx.flip ha ht hu hv r h,hy.flip hb ht hv hu s (by omega)⟩

end TruthMines.Results.StrictStability
