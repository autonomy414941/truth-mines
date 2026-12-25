module

public import TruthMines.Results.StrictStability.Lift

/-! A finite-control change of speed divides even dyadic valuations by two.
The four subblocks at digit j have weights (1,b,b,−1). In particular their
sum has absolute value two regardless of the free orientation b. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def len (j : ℕ) := 2^(2*j)

theorem len_pos (j : ℕ) : 0 < len j := by unfold len; positivity

theorem len_step (j : ℕ) : len (j+1) = 4 * len j := by
  unfold len
  rw [Nat.mul_add,pow_add]
  ring

def disp (w : ℕ → Z) (t : ℕ) := w t - 2*t

structure Rate (A : Clock) (w d : ℕ → Z) : Prop where
  unit (t : ℕ) : d t * d t = 1
  update (t : ℕ) (ht : 0 < t) ⦃i : ℕ⦄ ⦃e : Bool⦄ (hi : Dir i e (t-A.origin)) :
    d t = (-1 : Z)^(i/2) * (if i%2=0 then sgn (A.bit i ^^ e) else 1) * d (t-1)
  walk (t : ℕ) : disp w (t+1) = disp w t + d t

variable {A : Clock} {w d : ℕ → Z} {k j n m : ℕ}

namespace Rate

theorem copy (h : Rate A w d) (hn : Near (2*j) n A.origin)
    (hm : Near (2*j) m A.origin) {x : Z} (hx : d n = x*d m)
    (r : ℕ) (hr : r < len j) :
    d (n+r) = x*d (m+r) ∧ disp w (n+r) - disp w n = x * (disp w (m+r)-disp w m) := by
  induction r with
  | zero => simp [hx]
  | succ r ih =>
    obtain ⟨hd,hw⟩ := ih (by omega)
    have hdisp : disp w (n+(r+1)) - disp w n =
        x * (disp w (m+(r+1))-disp w m) := by
      rw [←add_assoc, ←add_assoc m, h.walk, h.walk]
      linear_combination hw+hd
    refine ⟨?_,hdisp⟩
    obtain ⟨i,e,hi,hu⟩ := Dir.nat_small (k := 2*j) (by omega : 0 < r+1) hr
    by_cases hlt : i+2 ≤ 2*j
    · rw [h.update _ (by omega) (hu.nat_add (hn.lower hlt)),
          h.update _ (by omega) (hu.nat_add (hm.lower hlt))]
      simp only [Nat.add_succ, Nat.succ_sub_one, hd]
      ring
    · have hodd : i%2=1 := by omega
      have move (t : ℕ) (ht : Near (2*j) t A.origin) :
          d (t+(r+1)) = (-1 : Z)^(i/2)*d (t+r) := by
        have hg : Near (i+1) (↑(t+(r+1)) - A.origin) (2^i) := by
          refine Near.trans ?_ hu.odd
          rw [Nat.cast_add t]
          simpa [Near,add_sub_right_comm] using ht.lower (show i+1 ≤ 2*j by omega)
        have hne : ↑(t+(r+1)) - A.origin ≠ 0 := by
          intro h0
          rw [h0] at hg
          exact (Dir.model i false).strict (by simpa using hg.symm)
        obtain ⟨a,b,ha⟩ := Dir.exists_dir hne
        have hai : a=i := by
          rcases lt_trichotomy a i with h1|h1|h1
          · exact False.elim (ha.strict ((((hg.lower (show i ≤ i+1 by omega)).trans (by
              simpa using (Dir.model i false).close :
                Near i (2^i) 0))).lower (by omega)))
          · exact h1
          · exact False.elim ((Dir.model i false).strict (by
              simpa using hg.symm.trans (ha.close.lower (show i+1 ≤ a by omega))))
        subst a
        rw [h.update _ (by omega) ha]
        simp [hodd]
      rw [move n hn,move m hm,hd]
      ring

theorem neg_sq (j : ℕ) : (-1:Z)^j * (-1:Z)^j = 1 := by
  rw [← mul_pow]
  simp

def EndSign (d : ℕ → Z) (a : Z) (j : ℕ) : Prop :=
  ∀ n : ℕ, Near (2*j) n a → d (n+len j-1) = (-1:Z)^j * d n

theorem subblock {a : Z} (hn : Near (2*(j+1)) n a) (l : ℕ) :
    Near (2*j) (↑(n+l*len j)) a :=
  (hn.lower (show 2*j ≤ 2*(j+1) by omega)).nat_mul l

theorem quarters (h : Rate A w d) (he : EndSign d A.origin j)
    (hn : Near (2*(j+1)) n A.origin) :
    d (n+len j) = sgn (A.bit (2*j)) * d n ∧
    d (n+2*len j) = sgn (A.bit (2*j)) * d n ∧
    d (n+3*len j) = -d n := by
  have hn' : Near (2*j+2) n A.origin := by simpa [mul_add] using hn
  have h₁ := h.update (n+len j) (Nat.add_pos_right _ (len_pos j))
    ((Dir.nat_unit (2*j)).nat_add hn')
  have h₃ := h.update (n+3*len j) (by have := len_pos j; omega)
    ((Dir.nat_three (2*j)).nat_add hn')
  have hg : Near (2*j+2) (↑(n+2*len j)-A.origin) (2^(2*j+1)) := by
    rw [Nat.cast_add, Nat.cast_mul, len, Nat.cast_pow, Nat.cast_ofNat, pow_succ,
      mul_comm (2:Z) (2^(2*j))]
    simpa [Near, add_sub_right_comm] using hn'
  have hnz : ↑(n+2*len j) - A.origin ≠ 0 := by
    intro h0
    rw [h0] at hg
    exact (Dir.model (2*j+1) false).strict (by simpa using hg.symm)
  obtain ⟨a,b,ha⟩ := Dir.exists_dir hnz
  have hai : a=2*j+1 := by
    have hu := (hg.lower (show 2*j+1 ≤ 2*j+2 by omega)).trans
      (by simpa using (Dir.model (2*j+1) false).close : Near (2*j+1) (2^(2*j+1)) 0)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact ha.strict (hu.lower (by omega))
    · exact (Dir.model (2*j+1) false).strict (by
        simpa using hg.symm.trans (ha.close.lower (show 2*j+2 ≤ a by omega)))
  subst a
  have h₂ := h.update (n+2*len j) (by have := len_pos j; omega) ha
  have he₁ := he _ (hn.lower (by omega))
  have he₂ := he _ (subblock hn 1)
  have he₃ := he _ (subblock hn 2)
  rw [show n+1*len j+len j=n+2*len j by omega] at he₂
  rw [one_mul] at he₂
  rw [show n+2*len j+len j=n+3*len j by omega] at he₃
  rw [he₁] at h₁
  rw [he₂] at h₂
  rw [he₃] at h₃
  simp only [show 2*j/2=j by omega, show 2*j%2=0 by omega, show (2*j+1)/2=j by omega,
    show (2*j+1)%2=1 by omega, ↓reduceIte, one_ne_zero, Bool.xor_true, Bool.xor_false,
    mul_one,sgn_not] at h₁ h₂ h₃
  have u₁ : d (n+len j)=sgn (A.bit (2*j))*d n := by
    rw [h₁]; linear_combination sgn (A.bit (2*j))*d n * neg_sq j
  have u₂ : d (n+2*len j)=sgn (A.bit (2*j))*d n := by
    rw [h₂,← mul_assoc,neg_sq,one_mul,u₁]
  refine ⟨u₁,u₂,?_⟩
  rw [h₃,u₂]
  linear_combination -(sgn (A.bit (2*j))^2*d n) * neg_sq j -
    d n * sgn_sq (A.bit (2*j))

theorem ends (h : Rate A w d) (j : ℕ) : EndSign d A.origin j := by
  induction j with
  | zero => intro n _; simp [len]
  | succ j ih =>
    intro n hn
    rw [show n+len (j+1)=n+3*len j+len j by rw [len_step]; omega,
      ih _ (subblock hn 3), (h.quarters ih hn).2.2, pow_succ]
    ring

end Rate
end TruthMines.Results.StrictStability
