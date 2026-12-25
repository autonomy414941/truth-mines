module

public import TruthMines.Results.StrictStability.Canonical
public import TruthMines.Results.StrictStability.Cover

/-! Local constraints on a stream indexed by the nonnegative integers. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

/-- Only the length of the initial marked segment is an input. -/
structure Rules (L : Type) where
  start : L → Prop
  marked : L → Bool
  next : L → L → Prop
  twice : L → L → Prop

variable {L : Type}

structure Rules.Run (R : Rules L) (M : ℕ) (f : ℕ → L) : Prop where
  start : R.start (f 0)
  marked (i : ℕ) : R.marked (f i) = decide (i < M)
  next (i : ℕ) : R.next (f i) (f (i+1))
  twice (i : ℕ) : R.twice (f i) (f (2*i))

abbrev Lab (L : Type) := Fin 4 × L

def color (i : ℕ) : Fin 4 := ⟨i%4,by omega⟩

def decorate (f : ℕ → L) (i : ℕ) : Lab L := (color i,f i)

/-- The graph checks successor at adjacent valuations and equality at equal
valuations. Both requirements are tests on a single pair of readings. -/
def Rules.adj (R : Rules L) (a b : Lab L) : Prop :=
  b.1 = color (a.1.val+1) ∧ (R.marked b.2 = true → R.marked a.2 = true) ∧
  R.next a.2 b.2

variable [DecidableEq L]

def PairCheck (R : Rules L) (x y : Face (Lab L)) : Prop :=
  x.guard y ∧ y.guard x ∧
  (levelTest x y 1 1 → x.label = y.label) ∧
  (levelTest x y 2 0 → R.adj y.label x.label)

variable {u v w : ℕ → Z} {x y : ℕ → Face (Lab L)} {A B : Clock} {R : Rules L}

theorem pair_sound (g : Grid u v) (hx : Feed u v x) (hy : Feed v u y)
    (check : ∀ t, 0 < t → PairCheck R (x t) (y t))
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign)) :
    ∃ a : ℕ → Lab L, Tape A u x a ∧ Tape B v y a ∧ ∀ i, R.adj (a i) (a (i+1)) := by
  have h₁ := fun t ht => (check t ht).1
  have h₂ := fun t ht => (check t ht).2.1
  obtain ⟨a,hta⟩ := get_tape g hx hy h₁ ha hb
  obtain ⟨b,htb⟩ := get_tape g.symm hy hx h₂ hb ha
  have l₁ : Link A B u v x := mix_sync g hx hy h₁ ha hb
  have l₂ : Link B A v u y := mix_sync g.symm hy hx h₂ hb ha
  have hab : a=b := by
    funext j
    obtain ⟨t,ht,hu,hv⟩ := g.levels A B j j
    have hh := (test_iff l₁ l₂ ha hb ht hu hv 1 1 (by decide)).mpr rfl
    exact (hta.atLevel ht hu).symm.trans (((check t ht).2.2.1 hh).trans (htb.atLevel ht hv))
  subst b
  refine ⟨a,hta,htb,fun i => ?_⟩
  obtain ⟨t,ht,hu,hv⟩ := g.levels A B (i+1) i
  have hh := (test_iff l₁ l₂ ha hb ht hu hv 2 0 (by decide)).mpr rfl
  rw [← hta.atLevel ht hu,← htb.atLevel ht hv]
  exact (check t ht).2.2.2 hh

theorem pair_complete {M : ℕ} {f : ℕ → L} (h : R.Run M f) (t : ℕ)
    (ht : 0 < t) (hu : u t ≠ 0) (hv : v t ≠ 0) :
    PairCheck R (canonical (decorate f) u v t) (canonical (decorate f) v u t) := by
  let a := decorate f
  refine ⟨canonical_guard _ _ _ _ _ hu hv, canonical_guard _ _ _ _ _ hv hu, ?_, ?_⟩
  · intro he
    have hh := (canonical_test a a u v t ht hu hv 1 1 (by decide)).mp he
    have hl : (u t).valuation = (v t).valuation := by omega
    exact congrArg a hl
  · intro he
    have hh := (canonical_test a a u v t ht hu hv 2 0 (by decide)).mp he
    change R.adj (decorate f (v t).valuation) (decorate f (u t).valuation)
    rw [show (u t).valuation=(v t).valuation+1 by omega]
    refine ⟨Fin.ext (by simp only [decorate,color]; omega),?_,h.next _⟩
    simp only [decorate,h.marked,decide_eq_true_eq]
    omega

omit [DecidableEq L] in
theorem Tape.unique {a b : ℕ → L} {x y : ℕ → Face L}
    (g : Grid u v) (h : Tape B v x a) (h' : Tape B v y b)
    (hh : ∀ t, 0 < t → (x t).label = (y t).label) : a=b := by
  funext j
  obtain ⟨t,ht,_,hv⟩ := g.levels base B 0 j
  exact (h.atLevel ht hv).symm.trans ((hh _ ht).trans (h'.atLevel ht hv))

omit [DecidableEq L] in
theorem Rules.prefix_mono {a : ℕ → Lab L} (h : ∀ i, R.adj (a i) (a (i+1))) {i j : ℕ}
    (hij : i ≤ j) (hj : R.marked (a j).2 = true) : R.marked (a i).2 = true := by
  induction hij with
  | refl => exact hj
  | step hle ih => exact ih ((h _).2.1 hj)

/-- The phase of the finite counter is forced modulo the full period.
If the clock's origin missed its zero class, the mark would reappear
after having disappeared. -/
def Pin (R : Rules L) (l : Lab L) (zero odd : Prop) : Prop :=
  (R.marked l.2 = true ↔ ¬zero) ∧ (odd → l.1 = 0 ∧ R.start l.2)

omit [DecidableEq L] in
theorem pin_sound (M : ℕ) (hm : 0 < M) (a : ℕ → Lab L) (z : Z)
    (ht : Tape A (fun n => n) x a) (h : ∀ i, R.adj (a i) (a (i+1)))
    (hp : ∀ t : ℕ, 0 < t → Pin R (x t).label (Near M t z) (¬Near 1 t z)) :
    R.start (a 0).2 ∧ (∀ i, R.marked (a i).2 = decide (i<M)) ∧ ∀ i, (a i).1 = color i := by
  have halign : Near M A.origin z := by
    by_contra hn
    obtain ⟨t,ht',hg⟩ := Near.exists_nat M z
    have hne : (t:Z)-A.origin ≠ 0 := by
      intro h₁
      exact hn (sub_eq_zero.mp h₁ ▸ hg)
    obtain ⟨i,e,hi⟩ := Dir.exists_dir hne
    have hl : i<M := by
      by_contra! hle
      exact hn (((show Near i t A.origin from Near.zero.mp hi.close).lower hle).symm.trans hg)
    have hno : R.marked (a i).2 ≠ true := by
      rw [←ht.atLevel ht' hi.odd]
      exact fun he => (hp t ht').1.mp he hg
    obtain ⟨r,hr,hu⟩ := Near.exists_nat (M+1) (A.origin+2^M)
    have hr' : Level M (r-A.origin) := by
      simpa [Near,Level,sub_add_eq_sub_sub] using hu
    have hx : ¬Near M r z := by
      intro h₁
      obtain ⟨_,hg⟩ := hr'.dir
      exact hn ((show Near M r A.origin from Near.zero.mp hg.close).symm.trans h₁)
    exact hno (Rules.prefix_mono h hl.le
      (by rw [←ht.atLevel hr hr']; exact (hp r hr).1.mpr hx))
  have pos (i : ℕ) : ∃ t : ℕ, 0 < t ∧ Level i (t-A.origin) := by
    obtain ⟨t,h₁,h₂⟩ := Near.exists_nat (i+1) (A.origin+2^i)
    exact ⟨t,h₁,by simpa [Near,Level,sub_add_eq_sub_sub] using h₂⟩
  obtain ⟨t,h₁,h₂⟩ := pos 0
  have hn : ¬Near 1 t z := by
    intro hg
    obtain ⟨_,hh⟩ := h₂.dir
    exact hh.strict (hg.trans (halign.symm.lower hm)).minus
  have hroot := (hp t h₁).2 hn
  rw [ht.atLevel h₁ h₂] at hroot
  refine ⟨hroot.2,fun i => ?_,fun i => ?_⟩
  · obtain ⟨r,hr,hi⟩ := pos i
    obtain ⟨e,he⟩ := hi.dir
    rw [←ht.atLevel hr hi]
    by_cases hlt : i<M
    · simp only [hlt, decide_true]
      exact (hp r hr).1.mpr fun hh => he.strict
        (((hh.trans halign.symm).lower hlt).minus)
    · have hnear := (show Near i r A.origin from Near.zero.mp he.close).lower (not_lt.mp hlt)
      have hno : R.marked (x r).label.2 ≠ true :=
        fun he => (hp r hr).1.mp he (hnear.trans halign)
      simpa [hlt] using hno
  · induction i with
    | zero => exact hroot.1
    | succ i ih =>
      rw [(h i).1,ih]
      exact Fin.ext (by simp only [color]; omega)

end TruthMines.Results.StrictStability
