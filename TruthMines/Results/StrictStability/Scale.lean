module

public import TruthMines.Results.StrictStability.Rate

/-! Block displacements and the valuation carried by an endpoint. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

variable {A : Clock} {w d : ℕ → Z} {k j n m : ℕ} {a x y : Z}

/-- An odd unit at a prescribed level. -/
def Level (j : ℕ) (x : Z) := Near (j+1) x (2^j)

theorem Level.dir (h : Level j x) : ∃ e, Dir j e x := by
  rcases Near.lift_bit h with h'|h'
  · exact ⟨false, by simpa [Dir] using h'⟩
  · exact ⟨true, Dir.move (by refine ⟨1, ?_⟩; rw [pow_succ]; simp; ring) h'⟩

theorem Level.ne (h : Level j x) : x ≠ 0 := by
  obtain ⟨e,g⟩ := h.dir
  exact g.ne

theorem Level.sign (j : ℕ) (e : Bool) : Level j (2^j*sgn e) := (Dir.model j e).odd

theorem Level.move (h : Level j x) (g : Near (j+1) y x) : Level j y :=
  g.trans h

theorem Near.minus {a b : Z} (h : Near k a b) : Near k (a-b) 0 :=
  Near.zero.mpr h

theorem level_cast_mul (k : ℕ) : Near (k+1) ((2:Z)*↑(len k)) 0 := by
  rw [len]
  push_cast
  rw [←pow_succ']
  exact Near.zero.mpr (pow_dvd_pow _ (by omega))

namespace Rate

theorem sum (h : Rate A w d) (j : ℕ) :
    ∃ e : Bool, ∀ n : ℕ, Near (2*j) n A.origin →
      disp w (n+len j) - disp w n = 2^j * sgn e * d n := by
  induction j with
  | zero =>
    exact ⟨false,fun n _ => by simp [len,h.walk]⟩
  | succ j ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e ^^ A.bit (2*j),fun n hn => ?_⟩
    obtain ⟨u₁,u₂,u₃⟩ := h.quarters (h.ends j) hn
    have h₀ := he n (hn.lower (by omega))
    have h₁ := he _ (subblock hn 1)
    have h₂ := he _ (subblock hn 2)
    have h₃ := he _ (subblock hn 3)
    rw [one_mul,u₁,show n+len j+len j=n+2*len j by omega] at h₁
    rw [u₂, show n+2*len j+len j=n+3*len j by omega] at h₂
    rw [u₃, show n+3*len j+len j=n+len (j+1) by rw [len_step]; omega] at h₃
    rw [sgn_xor,pow_succ]
    linear_combination h₀+h₁+h₂+h₃

theorem value_sign (h : Rate A w d) (n : ℕ) : ∃ e, d n = sgn e := by
  have hh : (d n - 1)*(d n + 1) = 0 := by linear_combination h.unit n
  rcases mul_eq_zero.mp hh with g|g
  · exact ⟨false, sub_eq_zero.mp g⟩
  · exact ⟨true, eq_neg_of_add_eq_zero_left g⟩

theorem block (h : Rate A w d) (hn : Near (2*k) n A.origin) :
    Level k (w (n+len k) - w n) := by
  obtain ⟨e,he⟩ := h.sum k
  obtain ⟨b,hb⟩ := h.value_sign n
  refine (Level.sign k (e ^^ b)).move ?_
  have hd := he n hn
  rw [hb] at hd
  rw [sgn_xor,←mul_assoc,←hd]
  unfold disp Near
  rw [Nat.cast_add,show w (n+len k)-w n -
      (w (n+len k)-2*(n+↑(len k))-(w n - 2*n)) = 2*↑(len k) by ring]
  exact Near.zero.mp (level_cast_mul k)

theorem multiple (h : Rate A w d) (hn : Near (2*k) n A.origin) (r : ℕ) :
    Near (k+1) (w (n+r*len k) - w n) (r * (2:Z)^k) := by
  induction r with
  | zero => simp [Near]
  | succ r ih =>
    have hh := h.block (hn.nat_mul r)
    have hs := Near.add ih hh
    rw [Nat.succ_mul,←add_assoc, Nat.cast_succ,add_mul,one_mul]
    convert hs using 1
    unfold len
    abel

theorem coarse (h : Rate A w d) (hn : Near (2*k) n A.origin)
    (hm : Near (2*k) m A.origin) : Near k (w m) (w n) := by
  have ordered (i l : ℕ) (hi : Near (2*k) i A.origin) (hl : Near (2*k) l A.origin)
      (hle : i ≤ l) : Near k (w l) (w i) := by
    have hh := (Near.of_nat.mp (hl.trans hi.symm))
    obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' hle).mp hh.symm
    rw [mul_comm] at hr
    rw [show l=i+r*len k by unfold len; omega]
    have hc := (h.multiple hi r).lower (show k ≤ k+1 by omega)
    exact Near.zero.mp (hc.trans (Near.zero.mpr (dvd_mul_left _ _)))
  rcases le_total n m with g|g
  · exact ordered n m hn hm g
  · exact (ordered m n hm hn g).symm

/-- An even valuation is halved if the two origins are aligned. -/
theorem half (h : Rate A w d) (o : Z)
    (sync : ∀ (k n : ℕ), Near (2*k) n A.origin → Near k (w n) o)
    (ht : Level (2*k) (n - A.origin)) : Level k (w n - o) := by
  obtain ⟨e,he⟩ := ht.dir
  have hn : Near (2*k) n A.origin := Near.zero.mp he.close
  let r : ℕ := if e then 1 else 3
  have hm : Near (2*(k+1)) (↑(n+r*len k)) A.origin := by
    obtain ⟨u,hu⟩ := he.form
    rw [Nat.mul_add, Nat.mul_one, Nat.cast_add, Nat.cast_mul, len, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨if e then u else u+1,?_⟩
    cases e <;> norm_num [r] at hu ⊢ <;> linear_combination hu
  have hh := (sync (k+1) _ hm).sub (h.multiple hn r)
  apply Level.move (x := -(r:Z) * 2^k)
  · unfold Level Near
    cases e
    · exact ⟨-2,by norm_num [r]; ring⟩
    · exact ⟨-1,by norm_num [r]; ring⟩
  · unfold Near at hh ⊢
    convert hh using 1
    ring

end Rate
end TruthMines.Results.StrictStability
