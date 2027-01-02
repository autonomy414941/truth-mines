module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

/-! Delete a row from the palette, retaining compatibility across an edge. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Combinatorics.OddCycleBlowups


def Agree (m : ℕ) (f g : ℕ → ℕ) :=
  ∀ i j, i < m → j < m → f i = g j → i = j

def Avoid (m : ℕ) (f : ℕ → ℕ) (t : ℕ) := ∀ i, i < m → t ≠ f i

def dropOne (n a t : ℕ) := if t = n then a else t

def shrink : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, _, t => t
  | m+1, n, f, t =>
    let p := dropOne (n+m) (f m)
    shrink m n (p ∘ f) (p t)

variable {m n : ℕ} {a b t u : ℕ} {f g : ℕ → ℕ}

private theorem bound (ha : a < n+1) (ht : t < n+1) (h : t ≠ a) :
    dropOne n a t < n := by unfold dropOne; split <;> omega

private theorem back (h : t ≠ b) (h' : u ≠ a)
    (e : dropOne n a t = dropOne n b u) : t = u := by
  unfold dropOne at e
  split at e <;> split at e <;> omega

private theorem step {z : ℕ} (h : Agree (m+1) f g) :
    Agree m (dropOne z (f m) ∘ f) (dropOne z (g m) ∘ g) := by
  intro i j hi hj e
  apply h i j (by omega) (by omega)
  apply back _ _ e
  · intro eq
    exact hi.ne (h i m (by omega) (by omega) eq)
  · intro eq
    exact hj.ne' (h m j (by omega) (by omega) eq.symm)

private theorem av {z : ℕ} (h : Avoid (m+1) g t) (h' : Agree (m+1) f g) :
    Avoid m (dropOne z (g m) ∘ g) (dropOne z (f m) t) := by
  intro i hi e
  apply h i (by omega)
  exact back (h m (by omega)) (fun he => hi.ne' (h' m i (by omega) (by omega) he.symm)) e

theorem shrink_lt (hf : ∀ i, i < m → f i < n+m) (ha : Agree m f f)
    (ht : t < n+m) (h : Avoid m f t) : shrink m n f t < n := by
  induction m generalizing f t with
  | zero => exact ht
  | succ m ih =>
    rw [shrink]
    refine ih ?_ (step ha) (bound (hf m (by omega)) ht (h m (by omega))) (av h ha)
    intro i hi
    apply bound (hf m (by omega)) (hf i (by omega))
    exact fun e => hi.ne (ha i m (by omega) (by omega) e)

theorem shrink_back (h : Agree m f g) (ha : Avoid m g t) (hb : Avoid m f u)
    (e : shrink m n f t = shrink m n g u) : t = u := by
  induction m generalizing f g t u with
  | zero => exact e
  | succ m ih =>
    rw [shrink, shrink] at e
    have hg : Agree (m+1) g f := fun i j hi hj he => (h j i hj hi he.symm).symm
    exact back (ha m (by omega)) (hb m (by omega)) (ih (step h) (av ha h) (av hb hg) e)

end TruthMines.Combinatorics.OddCycleBlowups

end

/-! Extend a coloring using the slots represented by an injective row. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Combinatorics.OddCycleBlowups


variable {V : Type} {E : V → V → Prop} {P Q : V → Prop} {a b r : ℕ}

def Paint (E : V → V → Prop) (P : V → Prop) (r : ℕ) :=
  ∃ c : V → ℕ, (∀ x, P x → c x < r) ∧
    ∀ x y, P x → P y → E x y → c x ≠ c y

theorem extend (hs : ∀ x y, E x y → E y x)
    (f : V → ℕ → ℕ) (hb : ∀ x, P x → ∀ i, i < a → f x i < b)
    (ha : ∀ x y, P x → P y → E x y → Agree a (f x) (f y))
    (stop : ∀ x, P x → ¬Q x → ∃ i, i < a ∧
      ∀ y, P y → E x y → Avoid a (f y) (f x i))
    (hr : b ≤ r) (sub : Paint E Q (a + (r-b))) : Paint E P r := by
  obtain ⟨c, hc, he⟩ := sub
  have pick : ∀ x, ∃ i, P x → ¬Q x → i < a ∧
      ∀ y, P y → E x y → Avoid a (f y) (f x i) := by
    intro x
    by_cases h : P x ∧ ¬Q x
    · obtain ⟨i, hi⟩ := stop x h.1 h.2
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨0, fun hp hq => (h ⟨hp,hq⟩).elim⟩
  choose i hi using pick
  let z x := if Q x then c x else i x
  let g x := if z x < a then f x (z x) else b + (z x - a)
  have hz : ∀ x, P x → a ≤ z x → Q x ∧ z x = c x := by
    intro x hp h
    unfold z at *
    split at h
    · rename_i hq
      exact ⟨hq, by simp [hq]⟩
    · rename_i hq
      exact (not_lt.mpr h (hi x hp hq).1).elim
  refine ⟨g, ?_, ?_⟩
  · intro x hp
    unfold g
    split
    · exact (hb x hp _ (by assumption)).trans_le hr
    · obtain ⟨hq, e⟩ := hz x hp (by omega)
      have := hc x hq
      omega
  · intro x y hp hpy hxy eq
    unfold g at eq
    split at eq <;> split at eq
    · rename_i hx hy
      by_cases qx : Q x
      · by_cases qy : Q y
        · have e := ha x y hp hpy hxy _ _ hx hy eq
          exact he x y qx qy hxy (by simpa [z, qx, qy] using e)
        · apply (hi y hpy qy).2 x hp (hs x y hxy) _ hx
          simpa [z, qy] using eq.symm
      · apply (hi x hp qx).2 y hpy hxy _ hy
        simpa [z, qx] using eq
    · have := hb x hp (z x) (by assumption)
      omega
    · have := hb y hpy (z y) (by assumption)
      omega
    · obtain ⟨qx, ex⟩ := hz x hp (by omega)
      obtain ⟨qy, ey⟩ := hz y hpy (by omega)
      exact he x y qx qy hxy (by omega)

end TruthMines.Combinatorics.OddCycleBlowups

end

/-! If the next row fails injectivity or overlaps an adjacent row, it
provides a color incompatible with every neighboring choice there. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Combinatorics.OddCycleBlowups


variable {V : Type} {E : V → V → Prop} {m k L : ℕ} {N : ℕ → ℕ → Prop}

def Clean (N : ℕ → ℕ → Prop) (m : ℕ) (u : ℕ → ℕ → ℕ) (i : ℕ) :=
  Agree m (u i) (u i) ∧ ∀ p, N i p → ∀ j, j < m → Avoid m (u p) (u i j)

def Good (N : ℕ → ℕ → Prop) (m : ℕ) (A : V → ℕ → ℕ → ℕ) (l : ℕ) (x : V) :=
  ∀ i, i < l → Clean N m (A x) i

structure Rows (E : V → V → Prop) (N : ℕ → ℕ → Prop) (m k L : ℕ) (A : V → ℕ → ℕ → ℕ) : Prop where
  sym : ∀ x y, E x y → E y x
  lt : ∀ x i, i ≤ L → ∀ j, j < m → A x i j < 2*m+k
  same : ∀ x y, E x y → ∀ i, i ≤ L → Agree m (A x i) (A y i)
  parent : ∀ i, i+1 ≤ L → ∃ p, p ≤ i ∧ N p (i+1)
  next : ∀ x y, E x y → ∀ i p, N i p → ∀ j, j < m → Avoid m (A y p) (A x i j)
  impossible : ∀ x, ¬ Good N m A (L+1) x

variable {A : V → ℕ → ℕ → ℕ} (R : Rows E N m k L A)
include R

theorem broken {x : V} {i : ℕ} (hi : i ≤ L) (h : ¬Clean N m (A x) i) :
    ∃ j, j < m ∧ ∀ y, E x y → Avoid m (A y i) (A x i j) := by
  by_contra! h'
  apply h
  constructor
  · intro j l hj hl e
    obtain ⟨y, hy, hn⟩ := h' j hj
    unfold Avoid at hn
    push Not at hn
    obtain ⟨z, hz, he⟩ := hn
    exact (R.same x y hy i hi j z hj hz he).trans
      (R.same x y hy i hi l z hl hz (e.symm.trans he)).symm
  · intro p hp j hj l hl e
    obtain ⟨y, hy, hn⟩ := h' j hj
    unfold Avoid at hn
    push Not at hn
    obtain ⟨z, hz, he⟩ := hn
    exact R.next y x (R.sym x y hy) i p hp z hz l hl (he.symm.trans e)

theorem advance {i r : ℕ} (hi : i+1 ≤ L) (hr : m+k ≤ r)
    (sub : Paint E (Good N m A (i+2)) (r-k)) :
    Paint E (Good N m A (i+1)) r := by
  obtain ⟨p,hp,hnp⟩ := R.parent i hi
  let f x j := shrink m (m+k) (A x p) (A x (i+1) j)
  have link : ∀ x y, E x y → ∀ j l, j < m → l < m →
      f x j = f y l → A x (i+1) j = A y (i+1) l := by
    intro x y he j l hj hl e
    apply shrink_back (R.same x y he p (by omega)) _ _ e
    · exact fun z hz eq => R.next y x (R.sym x y he) p (i+1) hnp z hz j hj eq.symm
    · exact fun z hz eq => R.next x y he p (i+1) hnp z hz l hl eq.symm
  rw [show r-k = m + (r-(m+k)) by omega] at sub
  refine extend R.sym f ?_ ?_ ?_ hr sub
  · intro x hx j hj
    obtain ⟨ha, hb⟩ := hx p (by omega)
    apply shrink_lt _ ha _ (fun z hz e => hb (i+1) hnp z hz j hj e.symm)
    · intro z hz
      have := R.lt x p (by omega) z hz
      omega
    · have := R.lt x (i+1) hi j hj
      omega
  · intro x y _ _ he j l hj hl e
    exact R.same x y he (i+1) hi j l hj hl (link x y he j l hj hl e)
  · intro x hx hn
    have h : ¬Clean N m (A x) (i+1) := by
      intro hc
      apply hn
      intro z hz
      by_cases e : z = i+1
      · subst z; exact hc
      · exact hx z (by omega)
    obtain ⟨j, hj, hj'⟩ := broken R hi h
    exact ⟨j, hj, fun y _ he l hl e => hj' y he l hl (link x y he j l hj hl e)⟩

end TruthMines.Combinatorics.OddCycleBlowups

end

/-! Start with two rows, then pay k colors per additional row. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Combinatorics.OddCycleBlowups


variable {V : Type} {E : V → V → Prop} {m k L : ℕ} {N : ℕ → ℕ → Prop} {A : V → ℕ → ℕ → ℕ}

theorem sweep (R : Rows E N m k L A) (j i r : ℕ) (hi : i+j = L)
    (hr : m+j*k ≤ r) : Paint E (Good N m A (i+1)) r := by
  induction j generalizing i r with
  | zero =>
    have : i = L := by omega
    subst i
    exact ⟨fun _ => 0, fun x hx => (R.impossible x hx).elim,
      fun x _ hx => (R.impossible x hx).elim⟩
  | succ j ih =>
    rw [Nat.succ_mul] at hr
    exact advance R (by omega) (by omega) (ih (i+1) (r-k) (by omega) (by omega))

theorem start (R : Rows E N m k L A) (hL : 1 ≤ L) (hk : (L-1)*k ≤ m) :
    Paint E (fun _ => True) (2*m+k) := by
  have sub := sweep R (L-1) 1 (2*m) (by omega) (by omega)
  obtain ⟨p,hp,hn⟩ := R.parent 0 hL
  have ep : p = 0 := by omega
  subst p
  let f (x : V) (j : ℕ) := if j < m then A x 0 j else A x 1 (j-m)
  have both : ∀ x y, E x y → Agree (2*m) (f x) (f y) := by
    intro x y he j l hj hl e
    unfold f at e
    split at e <;> split at e
    · exact R.same x y he 0 (by omega) _ _ (by omega) (by omega) e
    · exact (R.next x y he 0 1 hn j (by omega) (l-m) (by omega) e).elim
    · exact (R.next y x (R.sym x y he) 0 1 hn l (by omega) (j-m) (by omega) e.symm).elim
    · have := R.same x y he 1 hL (j-m) (l-m) (by omega) (by omega) e
      omega
  have stop : ∀ x, True → ¬Good N m A 2 x → ∃ j, j < 2*m ∧
      ∀ y, True → E x y → Avoid (2*m) (f y) (f x j) := by
    intro x _ hn
    by_cases h : Clean N m (A x) 0
    · have bad : ¬Clean N m (A x) 1 := by
        intro h'
        apply hn
        intro i hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact h
        · exact h'
      obtain ⟨j,hj,hb⟩ := broken R hL bad
      refine ⟨j+m, by omega, ?_⟩
      intro y _ he l hl e
      have := both x y he (j+m) l (by omega) hl e
      subst l
      exact hb y he j hj (by simpa [f, show ¬j+m < m by omega] using e)
    · obtain ⟨j,hj,hb⟩ := broken R (show 0 ≤ L by omega) h
      refine ⟨j, by omega, ?_⟩
      intro y _ he l hl e
      have := both x y he j l (by omega) hl e
      subst l
      exact hb y he j hj (by simpa [f, hj] using e)
  refine extend R.sym f ?_ (fun x y _ _ => both x y) stop (le_refl _) (by simpa using sub)
  intro x _ j hj
  unfold f
  split
  · exact R.lt x 0 (by omega) j (by omega)
  · exact R.lt x 1 hL (j-m) (by omega)

end TruthMines.Combinatorics.OddCycleBlowups

end
