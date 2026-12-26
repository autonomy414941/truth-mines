module

public import TruthMines.Results.EulerianBinary.Arcs

/-!
# The path of arcs of a given length

For length d the reference arc has left cut 0 for even d and right
cut 0 for odd d. Ordinary reflections move by one unit in the signed
coordinate k. At both ends of the path the same cut is at residue
one. There, both letters must change the length.
-/

@[expose] public section

namespace TruthMines.Results.EulerianBinary

structure Order (n : ℕ) : Prop where
  size : (3:ℤ) ≤ n
  parity : (n:ℤ)%2 = 1

def pos (d k : ℤ) :=
  if d%2 = 0 then (if k%2 = 0 then -k else k+1-d)
  else (if k%2 = 0 then -d-k else k+1)

def lo (n : ℕ) (d : ℤ) := if d%2 = 0 then d-n else -d

def onPath (n : ℕ) (d k : ℤ) := lo n d ≤ k ∧ k ≤ (n:ℤ)-1

def atEnd (n : ℕ) (d k : ℤ) := k = lo n d ∨ k = (n:ℤ)-1

def move (k : ℤ) (b : Bool) :=
  if k%2 = 0 then (if b then k-1 else k+1) else (if b then k+1 else k-1)

variable {n : ℕ} {d k l : ℤ} {z : ZMod n} {w : List Bool}

lemma reference (d : ℤ) : pos d 0 = if d%2 = 0 then 0 else -d := by simp [pos]

lemma unit_step (k : ℤ) (b : Bool) : move k b = k+1 ∨ move k b = k-1 := by
  unfold move
  split_ifs <;> tauto

lemma left (k : ℤ) : ∃ b, move k b = k-1 := by
  by_cases h : k%2 = 0
  · exact ⟨true,by simp [move,h]⟩
  exact ⟨false,by simp [move,h]⟩

lemma right (k : ℤ) : ∃ b, move k b = k+1 := by
  by_cases h : k%2 = 0
  · exact ⟨false,by simp [move,h]⟩
  exact ⟨true,by simp [move,h]⟩

lemma reflect (b : Bool) (d k : ℤ) :
    normal b (pos d k+d) = pos d (move k b) := by
  cases b <;> unfold pos normal move <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    <;> split_ifs <;> omega

private lemma one_iff (h : Order n) (ha : 1-2*(n:ℤ) < l) (hb : l < 1+2*(n:ℤ)) :
    (l : ZMod n) = 1 ↔ l = 1-n ∨ l = 1 ∨ l = 1+n := by
  have hn := h.size
  constructor
  · intro he
    by_cases h₁ : l < 1-n
    · have hh : ((l-1+n:ℤ) : ZMod n) = 0 := by push_cast; simp [he]
      have := small_zero (by omega) (by omega) hh
      omega
    by_cases h₂ : 1+n < l
    · have hh : ((l-1-n:ℤ) : ZMod n) = 0 := by push_cast; simp [he]
      have := small_zero (by omega) (by omega) hh
      omega
    rcases eq_or_ne l (1-n) with he'|hne
    · exact .inl he'
    rcases eq_or_ne l (1+n) with he'|hne'
    · exact .inr (.inr he')
    have hh : ((l-1:ℤ) : ZMod n) = 0 := by push_cast; simp [he]
    have := small_zero (by omega) (by omega) hh
    omega
  rintro (rfl|rfl|rfl) <;> simp

lemma contact (h : Order n) (hd : 2 ≤ d) (hn : d < n) (hp : onPath n d k) :
    ((↑(pos d k) : ZMod n) = 1 ↔ atEnd n d k ∧ d%2 = 0) ∧
    ((↑(pos d k+d) : ZMod n) = 1 ↔ atEnd n d k ∧ d%2 ≠ 0) := by
  have h₀ := h.size
  have h₁ := h.parity
  unfold onPath lo at hp
  have hh : 1-2*(n:ℤ) < pos d k ∧ pos d k+d < 1+2*(n:ℤ) := by
    unfold pos
    split_ifs at hp ⊢ <;> omega
  rw [one_iff h hh.1 (by omega),one_iff h (by omega) hh.2]
  unfold pos atEnd lo
  split_ifs at hp ⊢ <;> omega

lemma ordinary (H : Fiber z w l d) (hl : (l : ZMod n) ≠ 1) (hr : (↑(l+d) : ZMod n) ≠ 1)
    (b : Bool) : Fiber z (b::w) (normal b (l+d)) d := by
  apply H.next
  · rw [cut,ite_eq_right hr,add_zero]
  rw [cut,cut,ite_eq_right hl,ite_eq_right hr]
  cases b <;> simp [normal]

lemma travel (h : Order n) (hd : 2 ≤ d) (hn : d < n) (hp : onPath n d k)
    (he : ¬ atEnd n d k) (H : Fiber z w (pos d k) d) (b : Bool) :
    onPath n d (move k b) ∧ Fiber z (b::w) (pos d (move k b)) d := by
  constructor
  · have := unit_step k b
    unfold onPath at *
    unfold atEnd at he
    omega
  obtain ⟨hl,hr⟩ := contact h hd hn hp
  rw [← reflect]
  exact ordinary H (fun he' => he (hl.mp he').1) (fun he' => he (hr.mp he').1) b

end TruthMines.Results.EulerianBinary
