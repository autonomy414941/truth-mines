module

public import TruthMines.Results.StrictStability.Dyadic

/-! Synchronizing independent paperfolding words, without reading an
initial marker. The two axes must simultaneously cover every finite
dyadic grid. The controller checks only disjunctions of two bit equalities.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

/-- The parameter of a paperfolding word. At the single possible exceptional
position the observed sign is unrestricted. -/
structure Clock where
  origin : Z
  bit : ℕ → Bool

def Clock.At (A : Clock) (x : Z) (v : Bool) :=
  ∀ ⦃j : ℕ⦄ ⦃e : Bool⦄, Dir j e (x-A.origin) → v = (A.bit j ^^ e)

/-- Time zero is the instant before the first block is read. -/
def Reads (A : Clock) (u : ℕ → Z) (a : ℕ → Bool) :=
  ∀ t, 0 < t → A.At (u t) (a t)

/-- Every pair of residue classes occurs, at every precision. -/
def Grid (u v : ℕ → Z) :=
  ∀ (k : ℕ) (x y : Z), ∃ t, 0 < t ∧ Near k (u t) x ∧ Near k (v t) y

variable {u v : ℕ → Z} {A B C D : Clock} {a b c d : ℕ → Bool}
  {x y : Z} {i j : ℕ} {e f : Bool}

theorem Grid.symm (g : Grid u v) : Grid v u := by
  intro k x y
  obtain ⟨t, ht, h₁, h₂⟩ := g k y x
  exact ⟨t, ht, h₂, h₁⟩

theorem Clock.At.exists (A : Clock) (x : Z) : ∃ v, A.At x v := by
  by_cases hx : x-A.origin = 0
  · exact ⟨false, fun _ _ h => absurd hx h.ne⟩
  obtain ⟨j,e,h⟩ := Dir.exists_dir hx
  refine ⟨A.bit j ^^ e, fun i f g => ?_⟩
  obtain ⟨rfl,rfl⟩ := h.unique g
  rfl

theorem Clock.At.eq {p q : Bool} (h : A.At x p) (h' : A.At x q) (hx : x ≠ A.origin) :
    p = q := by
  obtain ⟨_,_,hh⟩ := Dir.exists_dir (sub_ne_zero.mpr hx)
  exact (h hh).trans (h' hh).symm

theorem Clock.At.stable {p : Bool} (h : A.At x p) (hx : x ≠ A.origin) :
    ∃ k, ∀ {y : Z} {q : Bool}, Near k y x → A.At y q → q = p := by
  obtain ⟨i,e,g⟩ := Dir.exists_dir (sub_ne_zero.mpr hx)
  exact ⟨i+2, fun hxy hh => (hh (g.move (hxy.sub_right _))).trans (h g).symm⟩

theorem Clock.arbitrary (A : Clock) (k : ℕ) (p : Bool) :
    ∃ y, Near k y A.origin ∧ y ≠ A.origin ∧ A.At y p := by
  let e := A.bit k ^^ p
  let y := A.origin + 2^k * sgn e
  have g : Dir k e (y-A.origin) := by simpa [y] using Dir.model k e
  refine ⟨y, Near.shift _ _ _, sub_ne_zero.mp g.ne, fun i f h => ?_⟩
  obtain ⟨rfl,rfl⟩ := g.unique h
  simp [e]

def translate (A : Clock) (x : Z) : Clock := ⟨A.origin+x,A.bit⟩

/-- A paperfolding word is determined by its values off its singularity.
We even allow one extra point to be omitted. -/
theorem Clock.rigid {r s : Z} (hs : s ≠ 0)
    (test : ∀ (x : Z) (p q : Bool), x ≠ A.origin → x ≠ C.origin → r+s*x ≠ D.origin →
      A.At x p → C.At x q → p=q) :
    A = C := by
  have extend (x : Z) (p q : Bool) (ha : x ≠ A.origin) (hc : x ≠ C.origin)
      (hp : A.At x p) (hq : C.At x q) : p=q := by
    by_cases h : r+s*x ≠ D.origin
    · exact test x p q ha hc h hp hq
    push Not at h
    obtain ⟨i,e,hi⟩ := Dir.exists_dir (sub_ne_zero.mpr ha)
    obtain ⟨j,f,hj⟩ := Dir.exists_dir (sub_ne_zero.mpr hc)
    let k := i+j+2
    let y := x + 2^k*1
    have hnear : Near k y x := Near.shift _ _ _
    have hi' := hi.move ((hnear.lower (show i+2 ≤ k by unfold k; omega)).sub_right _)
    have hj' := hj.move ((hnear.lower (show j+2 ≤ k by unfold k; omega)).sub_right _)
    have hd : r+s*y ≠ D.origin := by
      rw [← h]
      simp only [y, ne_eq, add_right_inj, mul_eq_mul_left_iff, add_eq_left,
        mul_one, hs, or_false]
      exact pow_ne_zero _ (by norm_num)
    obtain ⟨p',hp'⟩ := Clock.At.exists A y
    obtain ⟨q',hq'⟩ := Clock.At.exists C y
    have ht := test y p' q' (sub_ne_zero.mp hi'.ne) (sub_ne_zero.mp hj'.ne) hd hp' hq'
    exact (hp hi).trans ((hp' hi').symm.trans (ht.trans ((hq' hj').trans (hq hj).symm)))
  have ha : A.origin = C.origin := by
    by_contra hn
    obtain ⟨p,hp⟩ := Clock.At.exists C A.origin
    obtain ⟨k,hk⟩ := hp.stable hn
    obtain ⟨j,e,hj⟩ := Dir.exists_dir (sub_ne_zero.mpr hn)
    obtain ⟨y,hy,hy',hq⟩ := A.arbitrary (k+j+2) (!p)
    have g := hj.move ((hy.lower (show j+2 ≤ k+j+2 by omega)).sub_right _)
    obtain ⟨q,hq'⟩ := Clock.At.exists C y
    have ht := extend y (!p) q hy' (sub_ne_zero.mp g.ne) hq hq'
    have hq'' := hk (hy.lower (by omega)) hq'
    cases p <;> simp_all
  have hb : A.bit = C.bit := by
    funext j
    let y := A.origin + 2^j * sgn false
    have h : Dir j false (y-A.origin) := by simpa [y] using Dir.model j false
    have h' : Dir j false (y-C.origin) := ha ▸ h
    obtain ⟨p,hp⟩ := Clock.At.exists A y
    obtain ⟨q,hq⟩ := Clock.At.exists C y
    have ht := extend y p q (sub_ne_zero.mp h.ne) (sub_ne_zero.mp h'.ne) hp hq
    simpa [hp h,hq h'] using ht
  cases A
  cases C
  simp_all

/-- Approach the singularity of B from both sign cylinders. A and C must
then agree, since D has only one possible value at a regular point. -/
theorem probe {r s : Z} (hs : s ≠ 0) (g : Grid u v)
    (ha : Reads A u a) (hb : Reads B v b)
    (hc : Reads C (fun t => u t + r * v t) c)
    (hd : Reads D (fun t => v t + s * u t) d)
    (test : ∀ t, 0 < t → c t = a t ∨ d t = b t) :
    C = translate A (r*B.origin) := by
  suffices hh : A = translate C (-(r*B.origin)) by
    rw [hh]
    simp [translate]
  refine Clock.rigid (D := D) (r := B.origin) hs ?_
  intro x p q hx hx' hy hp hq
  have hn : x+r*B.origin ≠ C.origin := by
    simp [translate, ← sub_eq_add_neg, eq_sub_iff_add_eq] at hx'
    exact hx'
  have hq' : C.At (x+r*B.origin) q := by
    intro i e h
    exact hq (j := i) (e := e) (by simpa [translate, sub_eq_add_neg, add_assoc,
      add_left_comm, add_comm] using h)
  obtain ⟨w, hw⟩ := Clock.At.exists D (B.origin+s*x)
  obtain ⟨i,hi⟩ := hp.stable hx
  obtain ⟨j,hj⟩ := hq'.stable hn
  obtain ⟨k,hk⟩ := hw.stable hy
  obtain ⟨y,hy₁,hy₂,hw'⟩ := B.arbitrary (i+j+k) (!w)
  obtain ⟨l,hl⟩ := hw'.stable hy₂
  obtain ⟨t,ht,hu,hv⟩ := g (i+j+k+l) x y
  have hv' := (hv.lower (show i+j+k ≤ i+j+k+l by omega)).trans hy₁
  have ho := hi (hu.lower (by omega)) (ha t ht)
  have hc' := hj ((hu.lower (by omega)).add ((hv'.lower (by omega)).mul _)) (hc t ht)
  have hd' := hk ((hv'.lower (by omega)).add ((hu.lower (by omega)).mul _)) (hd t ht)
  have hb' := hl (hv.lower (by omega)) (hb t ht)
  rcases test t ht with ht'|ht'
  · exact ho.symm.trans (ht'.symm.trans hc')
  · rw [hd',hb'] at ht'
    cases w <;> contradiction

end TruthMines.Results.StrictStability
