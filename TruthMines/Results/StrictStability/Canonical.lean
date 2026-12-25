module

public import TruthMines.Results.StrictStability.Faces

/-! Completeness of the finite comparison rules. The initial phases for
a witness path can all be zero. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open scoped Classical

def digit (x : Z) := decide (Dir x.valuation true x)

theorem Dir.digit_eq {j : ℕ} {e : Bool} {x : Z} (h : Dir j e x) : digit x = e := by
  unfold digit
  rw [h.level]
  cases e
  · have hn : ¬ Dir j true x := fun ht => by have := (ht.unique h).2; contradiction
    simp [hn]
  · simp [h]

theorem has_level {x : Z} (h : x ≠ 0) : Level x.valuation x := by
  obtain ⟨j,e,hj⟩ := Dir.exists_dir h
  rw [hj.level]
  exact hj.odd

theorem Level.val_eq {x : Z} {j : ℕ} (h : Level j x) : x.valuation=j := by
  obtain ⟨e,he⟩ := h.dir
  exact he.level

def base : Clock := ⟨0,fun _ => false⟩

theorem base_at (x : Z) : base.At x (digit x) := by
  intro j e h
  simp [base] at h ⊢
  exact h.digit_eq

variable {L : Type} [DecidableEq L]

def readLabel (a : ℕ → L) (x : Z) (z : Option L) :=
  digit x ^^ selectorBit (a x.valuation) z

def canonical (a : ℕ → L) (u v : ℕ → Z) (t : ℕ) : Face L where
  sign := digit (u t)
  label := a (u t).valuation
  mix r z := readLabel a (u t+2^r.val*v t) z

variable (a b : ℕ → L) (u v : ℕ → Z)

theorem canonical_feed : Feed u v (canonical a u v) := by
  rintro ⟨s,z⟩
  refine ⟨⟨0,fun i => selectorBit (a i) z⟩, ?_⟩
  intro t ht j e h
  have hh : Dir j e (u t + ↑(slope s)*v t) := by simpa using h
  change (canonical a u v t).out (s,z) = (selectorBit (a j) z ^^ e)
  have he : (canonical a u v t).out (s,z) =
      readLabel a (u t + ↑(slope s)*v t) z := by
    cases s <;> simp [Face.out,Face.mask,canonical,readLabel,slope]
  rw [he,readLabel,hh.digit_eq,hh.level,Bool.xor_comm]

theorem canonical_raw :
    Reads base u (fun t => (canonical a u v t).sign) :=
  fun _ _ => base_at _

theorem canonical_link : Link base base u v (canonical a u v) := by
  intro r t ht
  simpa [canonical,readLabel,selectorBit,translate,base] using base_at (u t + 2^r.val*v t)

theorem readLabel_steady {i j : ℕ} {x y : Z} (hx : Level i x) (hy : Level j y)
    (r : Fin 4) (h : i+2 ≤ j+r.val) (z : Option L) :
    readLabel a (x+2^r.val*y) z = readLabel a x z := by
  obtain ⟨e,he⟩ := hx.dir
  obtain ⟨f,hf⟩ := hy.dir
  have hg := he.steady hf _ h
  simp only [readLabel,hg.digit_eq,hg.level,he.level,he.digit_eq]

theorem canonical_guard (t : ℕ) (hu : u t ≠ 0) (hv : v t ≠ 0) :
    (canonical a u v t).guard (canonical b v u t) := by
  intro r z
  by_cases h : (u t).valuation+2 ≤ (v t).valuation+r.val
  · exact Or.inl (readLabel_steady a (has_level hu) (has_level hv) r h z)
  · right
    have hh := readLabel_steady b (has_level hv) (has_level hu) (3 : Fin 4) (by omega) none
    simpa [canonical,readLabel,selectorBit] using hh

theorem canonical_test (t : ℕ) (ht : 0 < t) (hu : u t ≠ 0) (hv : v t ≠ 0)
    (r s : Fin 4) (h : r.val+s.val=2) :
    levelTest (canonical a u v t) (canonical b v u t) r s ↔
      (u t).valuation+1 = (v t).valuation+r.val := by
  exact test_iff (canonical_link a u v) (canonical_link b v u) (canonical_raw a u v)
    (canonical_raw b v u) ht (by simpa [base] using has_level hu)
    (by simpa [base] using has_level hv) r s h

end TruthMines.Results.StrictStability
