module

public import TruthMines.Results.StrictStability.Scale

/-! Lifting the residues of the variable-speed coordinate, one binary
digit at a time. Normalization by the endpoint sign makes the low digits
independent of which aligned block is used. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

variable {A : Clock} {w d : ℕ → Z} {k j n m : ℕ}

namespace Rate

def normOffset (w d : ℕ → Z) (n r : ℕ) :=
  2*(r:Z) + (disp w (n+r) - disp w n) * d (n+r)

theorem agree (h : Rate A w d) (hn : Near (2*k) n A.origin)
    (hm : Near (2*k) m A.origin) (r : ℕ) (hr : r < len k) :
    normOffset w d n r = normOffset w d m r := by
  let c := d n*d m
  have hc : d n = c*d m := by simp [c,mul_assoc,h.unit]
  have hc' : c*c=1 := by rw [show c*c=(d n*d n)*(d m*d m) by unfold c; ring,h.unit,h.unit,one_mul]
  obtain ⟨hx,hy⟩ := h.copy hn hm hc r hr
  unfold normOffset
  rw [hx,hy]
  linear_combination ((disp w (m+r)-disp w m)*d (m+r))*hc'

theorem add_digit (h : Rate A w d) (hn : Near (2*k) n A.origin)
    (r : ℕ) (hr : r < len k) :
    Level k (normOffset w d n (len k+r) - normOffset w d n r) := by
  have hm : Near (2*k) (↑(n+len k)) A.origin := hn.nat_add
  rw [h.agree hn hm r hr]
  obtain ⟨e,he⟩ := h.sum k
  obtain ⟨f,hf⟩ := h.value_sign n
  obtain ⟨b,hb⟩ := h.value_sign (n+len k+r)
  apply (Level.sign k ((e ^^ f) ^^ b)).move
  unfold normOffset
  rw [←add_assoc n, Nat.cast_add,sgn_xor,sgn_xor,←hf,←hb]
  unfold Near
  convert Near.zero.mp (level_cast_mul k) using 1
  linear_combination d (n+len k+r) * he n hn

theorem norm_surj (h : Rate A w d) (k n : ℕ) (hn : Near (2*k) n A.origin) (x : Z) :
    ∃ r : ℕ, r < len k ∧ Near k (normOffset w d n r) x := by
  induction k with
  | zero => exact ⟨0,len_pos _,by simp [Near]⟩
  | succ k ih =>
    have hn' := hn.lower (show 2*k ≤ 2*(k+1) by omega)
    obtain ⟨r, hr, hu⟩ := ih hn'
    rw [len_step]
    rcases Near.lift_bit hu.symm with h'|h'
    · exact ⟨r,by omega,h'.symm⟩
    · refine ⟨len k+r,by omega,Near.trans ?_ h'.symm⟩
      have hh := h.add_digit hn' r hr
      unfold Level Near at hh
      unfold Near
      convert hh using 1
      ring

theorem extract (h : Rate A w d) (hn : Near (2*(k+1)) n A.origin) (x : Z) :
    ∃ r : ℕ, r < len (k+1) ∧ Near k (w (n+r)) x := by
  have ha := hn.lower (show 2*k ≤ 2*(k+1) by omega)
  obtain ⟨r,hr,hx⟩ := h.norm_surj k n ha (x-w n)
  have pick : ∃ t : ℕ, (t=0 ∨ t=3) ∧ d (n+t*len k+r) = 1 := by
    obtain ⟨e,he⟩ := h.value_sign (n+r)
    cases e
    · exact ⟨0,Or.inl rfl,by simpa using he⟩
    · have hq := (h.quarters (h.ends k) hn).2.2
      have he' := (h.copy (subblock hn 3) ha (x := -1) (by simpa using hq) r hr).1
      exact ⟨3,Or.inr rfl, by simpa [he] using he'⟩
  obtain ⟨t,ht,he⟩ := pick
  let m := n+t*len k
  have hm : Near (2*k) m A.origin := subblock hn t
  rw [h.agree ha hm r hr] at hx
  have hw : w (m+r) = w m + normOffset w d m r := by
    unfold normOffset disp
    rw [show d (m+r)=1 from he, Nat.cast_add]
    ring
  refine ⟨t*len k+r,?_,?_⟩
  · rw [len_step]
    rcases ht with rfl|rfl <;> omega
  · rw [←add_assoc, hw]
    simpa using (h.coarse ha hm).add hx

theorem blocks (h : Rate A w d) : Blocks A w where
  cover k j n hj hn x := by
    obtain ⟨r,hr,hu⟩ := h.extract (k := k) (n := n) (hn.lower (by omega)) x
    exact ⟨r,hr.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)),hu⟩
  repeatDigit k j m hj hm r hr := by
    have hm' : Near (2*(j+1)) m A.origin := by simpa [mul_add] using hm
    obtain ⟨h₁,h₂,_⟩ := h.quarters (h.ends j) hm'
    let a := m+len j
    let b := a+len j
    have ha : Near (2*j) a A.origin := (hm.lower (show 2*j ≤ 2*j+2 by omega)).nat_add
    have hb : Near (2*j) b A.origin := ha.nat_add
    have hba : d b = 1*d a := by
      rw [one_mul,show b=m+2*len j by unfold b a; omega]
      exact h₂.trans h₁.symm
    have hw := (h.copy hb ha hba r hr).2
    have hu : w (b+r)-w (a+r)=w b-w a := by
      unfold disp at hw
      simp only [Nat.cast_add] at hw
      linear_combination hw
    change Near k (w (b+r)) (w (a+r))
    unfold Near
    rw [hu]
    exact (h.coarse ha hb).lower hj

end Rate
end TruthMines.Results.StrictStability
