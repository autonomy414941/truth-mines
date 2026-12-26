module

public import TruthMines.Results.StrictStability.Blocks

/-! A choice of the high base-four digits allows the auxiliary reading to
cover all residues while keeping the main reading fixed. This is a finite
level lifting argument. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

variable {A : Clock} {u v : ℕ → Z} {k q n m : ℕ} {e : Bool}

theorem Dir.digit_one_or_three {a : Z} (hn : Near (q+2) n a) (e : Bool) :
    ∃ m : ℕ, n ≤ m ∧ m ≤ n + 2^(q+1) ∧ Near (q+1) m a ∧
      Dir q e (↑(m+2^q)-a) := by
  cases e
  · exact ⟨n, le_rfl, Nat.le_add_right _ _, hn.lower (by omega), (Dir.nat_unit _).nat_add hn⟩
  · refine ⟨n+2^(q+1), Nat.le_add_right _ _, le_rfl,
      (hn.lower (show q+1 ≤ q+2 by omega)).nat_add, ?_⟩
    rw [show n+2^(q+1)+2^q = n+3*2^q by rw [pow_succ]; omega]
    exact (Dir.nat_three _).nat_add hn

/-- Switching a high digit from 1 to 2 changes two signed Gray bits.
Its immediate higher neighbor can be chosen to make the changes agree. -/
theorem Slow.switch (h : Slow A v) (hn : Near (q+4) n A.origin) (hk : k ≤ q) :
    ∃ m : ℕ, n ≤ m ∧ m ≤ n + 2^(q+3) ∧ Near (q+3) m A.origin ∧
      ∀ r < 2^q, Near k (v (m+2^(q+1)+2^(q+1)+r))
        (v (m+2^(q+1)+r) + sgn (!A.bit q)) := by
  let e := A.bit (q+2) ^^ (!A.bit q)
  obtain ⟨m,hm₁,hm₂,hm,hend⟩ := Dir.digit_one_or_three (q := q+2) hn e
  refine ⟨m,hm₁,hm₂,hm,fun r hr => ?_⟩
  let a := m+2^(q+1)
  let b := a+2^(q+1)
  have he : b=m+2^(q+2) := by
    dsimp [b,a]
    rw [pow_succ _ (q+1)]
    omega
  have ha := (hm.lower (show q+1 ≤ q+3 by omega)).nat_add
  have hb : Near (q+1) b A.origin := ha.nat_add
  have hc : Dir q true (↑(a+2^q) - A.origin) := by
    rw [show a+2^q=m+3*2^q by unfold a; rw [pow_succ]; omega]
    exact (Dir.nat_three _).nat_add (hm.lower (by omega))
  have hi := h.interior q a ha
  have hm' := h.inc (by positivity) hc
  have he' : Dir (q+2) e (↑b-A.origin) := by rw [he]; exact hend
  have he'' := h.inc (r := b) (by unfold b; positivity) he'
  have hu := h.same hb ha r hr
  have hs : (A.bit (q+2) ^^ e) = (!A.bit q) := by simp [e]
  rw [hs] at he''
  rw [Bool.xor_true] at hm'
  have hdiff : height v (b+r) - height v (a+r) = 2 * sgn (!A.bit q) := by
    change height v (b-1) - height v a =
      height v (a+2^q) - height v (a+2^q-1) at hi
    linear_combination hi + hm' + he'' + hu
  unfold height at hdiff
  simp only [b, a, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hdiff
  have hz : v (a+2^(q+1)+r) - (v (a+r)+sgn (!A.bit q)) = (2:Z)^q*3 := by
    apply mul_left_cancel₀ (by norm_num : (2:Z) ≠ 0)
    unfold a
    linear_combination hdiff
  change Near k (v (a+2^(q+1)+r)) _
  unfold Near
  rw [hz]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _

/-- A time coordinate to which the lifting construction applies. -/
structure Blocks (A : Clock) (u : ℕ → Z) : Prop where
  cover (k j n : ℕ) (hj : k+1 ≤ j) (hn : Near (2*j) n A.origin) (x : Z) :
    ∃ r : ℕ, r < 2^(2*j) ∧ Near k (u (n+r)) x
  repeatDigit (k j m : ℕ) (hj : k ≤ j) (hm : Near (2*j+2) m A.origin)
    (r : ℕ) (hr : r < 2^(2*j)) :
    Near k (u (m+2^(2*j)+2^(2*j)+r)) (u (m+2^(2*j)+r))

theorem Blocks.linear (A : Clock) : Blocks A (fun n => n) where
  cover k j n hj _ x := by
    obtain ⟨r, hr, h⟩ := Near.residue (k := k) (x-n)
    refine ⟨r, hr.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)), ?_⟩
    push_cast
    simpa [add_comm, sub_add_cancel] using h.add_right n
  repeatDigit k j m hj _ r _ := by
    push_cast
    apply Near.add_right
    simpa using (Near.shift (2*j) (↑m+(2:Z)^(2*j)) 1).lower (show k ≤ 2*j by omega)

/-- On a sufficiently large aligned block, one can prescribe u mod 2^k and
still obtain an interval of L+1 successive residues for v. -/
theorem Blocks.lift (U : Blocks A u) (V : Slow A v) (k L : ℕ) (x : Z)
    (n j : ℕ) (hj : k+1+3*L ≤ j) (hn : Near (2*j) n A.origin) :
    ∃ y : Z, ∀ i : ℕ, i ≤ L → ∃ r : ℕ, r < 2^(2*j) ∧
      Near k (u (n+r)) x ∧ Near k (v (n+r)) (y+i) := by
  induction L generalizing n j with
  | zero =>
    obtain ⟨r, hr, hu⟩ := U.cover k j n (by omega) hn x
    exact ⟨v (n+r), fun i hi => ⟨r,hr,hu,by simp [show i=0 by omega, Near]⟩⟩
  | succ L ih =>
    obtain ⟨p,hp⟩ : ∃ p, j=p+3 := ⟨j-3, by omega⟩
    subst j
    let q := 2*p+1
    have hh : Near (q+4) n A.origin := hn.lower (by unfold q; omega)
    obtain ⟨m,hm,hm',hm₁,hv⟩ := V.switch hh (k := k) (by unfold q; omega)
    let a := m+2^(q+1)
    have ha : Near (q+1) a A.origin := (hm₁.lower (show q+1 ≤ q+3 by omega)).nat_add
    obtain ⟨y,hy⟩ := ih a p (by omega) (ha.lower (show 2*p ≤ q+1 by unfold q; omega))
    let good := fun z : Z => ∃ r : ℕ, r < 2^(2*(p+3)) ∧
        Near k (u (n+r)) x ∧ Near k (v (n+r)) z
    have pair (i : ℕ) (hi : i ≤ L) :
        good (y+i) ∧ good (y+i+sgn (!A.bit q)) := by
      obtain ⟨r, hr, hu, hw⟩ := hy i hi
      have hr' : r < 2^q := hr.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold q; omega))
      have ht : 2*(p+1)=q+1 := by unfold q; omega
      have hrep := U.repeatDigit k (p+1) m (by omega)
        (by rw [ht]; exact hm₁) r (by rw [ht]; rw [pow_succ]; omega)
      rw [ht] at hrep
      have hlim : a+2^(q+1)+r < n+2^(2*(p+3)) := by
        rw [show 2*(p+3)=q+5 by unfold q; omega, pow_add _ q 5]
        unfold a
        rw [pow_add _ q 3] at hm'
        rw [pow_succ]
        omega
      have hlo : n ≤ a := by unfold a; omega
      constructor
      · refine ⟨a+r-n, by omega, ?_⟩
        rw [Nat.add_sub_of_le (by omega : n ≤ a+r)]
        exact ⟨hu,hw⟩
      · refine ⟨a+2^(q+1)+r-n, by omega, ?_⟩
        rw [Nat.add_sub_of_le (by omega : n ≤ a+2^(q+1)+r)]
        exact ⟨hrep.trans hu, (hv r hr').trans (hw.add_right _)⟩
    cases he : (!A.bit q) with
    | false =>
      refine ⟨y,fun i hi => ?_⟩
      cases i with
      | zero => exact (pair 0 (Nat.zero_le _)).1
      | succ i =>
        simpa [he,Nat.cast_succ,← add_assoc] using (pair i (by omega)).2
    | true =>
      refine ⟨y-1,fun i hi => ?_⟩
      cases i with
      | zero =>
        simpa [he,sub_eq_add_neg] using (pair 0 (Nat.zero_le _)).2
      | succ i =>
        rw [Nat.cast_succ, show y-1+(i+1)=y+i by ring]
        exact (pair i (by omega)).1

theorem Blocks.grid (U : Blocks A u) (V : Slow A v) : Grid u v := by
  intro k x y
  let j := k+1+3*2^k
  obtain ⟨n,hn,ha⟩ := Near.exists_nat (2*j) A.origin
  obtain ⟨z,hz⟩ := U.lift V k (2^k) x n j (le_refl _) ha
  obtain ⟨i,hi,hu⟩ := Near.residue (k := k) (y-z)
  obtain ⟨r,_,h₁,h₂⟩ := hz i hi.le
  refine ⟨n+r,by omega,h₁,h₂.trans ?_⟩
  simpa [add_comm] using hu.add_right z

end TruthMines.Results.StrictStability
