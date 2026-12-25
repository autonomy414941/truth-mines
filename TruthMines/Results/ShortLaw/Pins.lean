module

public import TruthMines.Results.ShortLaw.Wheel

/-!
# Routing the ends of periodic walks

Every maximal run uses its own cycle. Two runs may have a common
shoulder or meet at a single vertex. At a shared vertex we name extra
branches by the successive outgoing letters up to depth P. The last
letter at that depth distinguishes the two sides by reduction.
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

inductive Pin
  | tree (x : ℕ) (s : List Sym)
  | mid (I : Span) (z : ℕ)
deriving DecidableEq

def root (x : ℕ) := Pin.tree x []

def ray (f : ℕ → Sym) : ℕ → List Sym
  | 0 => []
  | k+1 => f k :: ray f k

@[simp] theorem ray_len (f : ℕ → Sym) (k : ℕ) : (ray f k).length = k := by
  induction k <;> simp [ray, *]

def west (w : Tape) (P x t : ℕ) := bar (w (x+P-1-t))
def east (w : Tape) (P x t : ℕ) := w (x-P+t)

def paint (w : Tape) (P : ℕ) (I : Span) (q z : ℕ) : Pin :=
  let d := I.len % q
  if z ≤ P then root (I.lo+z)
  else if z ≤ d ∧ d ≤ z+P then root (I.hi-(d-z))
  else if q ≤ z+P then .tree I.lo (ray (west w P I.lo) (q-z))
  else if d < z ∧ z ≤ d+P then .tree I.hi (ray (east w P I.hi) (z-d))
  else .mid I z

def tag (w : Tape) (P : ℕ) (q : ℕ) (I : Span) (i : ℕ) :=
  paint w P I q (ph I q i)

variable {P n i j x k q z : ℕ} {I : Span} {w : Tape}

theorem Fits.start (h : Fits P I q) (w : Tape) (hi : I.lo ≤ i) (hi' : i ≤ I.lo+P) :
    tag w P q I i = root i := by
  have := h.right
  have hh : i-I.lo < q := by omega
  simp only [tag,paint,ph,Nat.mod_eq_of_lt hh, ite_eq_left (show i-I.lo ≤ P by omega),
    Nat.add_sub_of_le hi]

theorem Fits.finish (h : Fits P I q) (w : Tape) (hi : i ≤ I.hi) (hi' : I.hi ≤ i+P) :
    tag w P q I i = root i := by
  have := h.long
  have hl := h.left
  have hr := h.right
  have he : ph I q i + (I.hi-i) = I.len%q := by
    have hu := Nat.mod_lt (i-I.lo) h.qpos
    have hd := Nat.mod_le I.len q
    have he : I.len = (I.hi-i)+(i-I.lo) := by unfold Span.len; omega
    let r := I.hi-i
    have hf : (r+(i-I.lo)) % q = I.len%q := by unfold r; rw [← he]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show r < q by unfold r; omega)] at hf
    have hh : r ≤ P := by unfold r; omega
    by_cases hc : q ≤ r + (i-I.lo)%q
    · rw [Nat.mod_eq_sub_mod hc,
        Nat.mod_eq_of_lt (show r+(i-I.lo)%q-q < q by omega)] at hf
      omega
    rw [Nat.mod_eq_of_lt (by omega : r+(i-I.lo)%q < q)] at hf
    unfold r at hf
    unfold ph; omega
  unfold tag paint
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show I.hi - (I.len % q - ph I q i) = i by omega]

theorem Fits.rays (h : Fits P I q) (w : Tape) (hk : k ≤ P) :
    paint w P I q (I.len%q+k) = .tree I.hi (ray (east w P I.hi) k) ∧
    (0 < k → paint w P I q (q-k) = .tree I.lo (ray (west w P I.lo) k)) := by
  have hl := h.left
  have hr := h.right
  unfold paint
  dsimp only
  constructor
  · by_cases he : k = 0
    · subst k
      simp [show ¬ I.len%q ≤ P by omega,root,ray]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      show I.len%q+k-I.len%q = k by omega]
  intro
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show q-(q-k)=k by omega]

theorem Fits.end_phase (h : Fits P I q) {i : ℕ} (hi : I.lo ≤ i) (hi' : i ≤ I.hi)
    (e : ph I q i ≤ I.len%q) (e' : I.len%q ≤ ph I q i+P) :
    ph I q (I.hi - (I.len%q-ph I q i)) = ph I q i := by
  let j := I.hi - (I.len%q-ph I q i)
  have := h.long
  have hs : j-I.lo+(I.len%q-ph I q i) = I.len := by
    unfold j; rw [show I.len = I.hi-I.lo from rfl] at *; omega
  have hlt : ph I q i < q := Nat.mod_lt _ h.qpos
  conv_rhs => rw [← Nat.mod_eq_of_lt hlt]
  apply Nat.ModEq.add_right_cancel' (I.len%q-ph I q i)
  change (j-I.lo+(I.len%q-ph I q i)) % q = (ph I q i+(I.len%q-ph I q i)) % q
  rw [hs,Nat.add_sub_of_le e,Nat.mod_mod]

end TruthMines.Results.ShortLaw
