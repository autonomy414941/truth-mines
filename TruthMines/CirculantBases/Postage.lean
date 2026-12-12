import TruthMines.CirculantBases.FactorialBound

/-!
# Postage stamps on an interval

One extra summand lifts a cyclic basis to the integers. Large targets use
one multiple of the modulus to correct the carry. A small ordinary radix
basis handles targets too small for this correction.
-/

open Finset Nat

namespace CirculantBases

variable {k d n : ℕ}

/-- An interval covered with exactly k summands from at most d
nonnegative denominations. A zero denomination, if used, costs one. -/
def Stamps (k d n : ℕ) : Prop :=
  ∃ S : Finset ℕ, #S ≤ d ∧ ∀ x ≤ n,
    ∃ y : Fin k → ℕ, (∀ i, y i ∈ S) ∧ ∑ i, y i = x

theorem Stamps.cyclic (h : Stamps k d n) : HasBasis k 1 d (n+1) := by
  obtain ⟨S,hs,hS⟩ := h
  refine ⟨S.image Nat.cast,card_image_le.trans hs,by simp,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := hS x.val (Nat.le_of_lt_succ x.val_lt)
  refine ⟨fun i => (y i : ZMod (n+1)),fun i => mem_image.mpr ⟨_,hy i,rfl⟩,?_⟩
  rw [← Nat.cast_sum, he, ZMod.natCast_zmod_val]

private lemma small_targets (r : ℕ) (hr : 0 < r) (k : ℕ) :
    ∃ S : Finset ℕ, #S ≤ k*r ∧ ∀ x < r^k,
      ∃ y : Fin k → ℕ, (∀ i, y i ∈ S) ∧ ∑ i, y i = x := by
  induction k with
  | zero =>
    refine ⟨∅, by simp, fun x hx => ⟨fun _ => 0, by simp, ?_⟩⟩
    simp at hx
    simp [hx]
  | succ k ih =>
    obtain ⟨S,hs,hS⟩ := ih
    refine ⟨range r ∪ S.image (r * ·), ?_, fun x hx => ?_⟩
    · apply (card_union_le _ _).trans
      rw [card_range, succ_mul, add_comm]
      exact Nat.add_le_add_right (card_image_le.trans hs) _
    · rw [pow_succ] at hx
      obtain ⟨y,hy,he⟩ := hS (x/r) ((Nat.div_lt_iff_lt_mul hr).mpr hx)
      refine ⟨Fin.cons (x%r) (fun i => r*y i), ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact mem_union_left _ (mem_range.mpr (Nat.mod_lt x hr))
        · exact mem_union_right _ (mem_image.mpr ⟨y j,hy j,rfl⟩)
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_sum, he,
          Nat.mod_add_div]

private lemma integer_lift {r l : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hsmall : k*n ≤ r^(k+1)) (h : HasBasis k 1 d n) :
    Stamps (k+1) (d + (l+1) + (k+1)*r) (l*n) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨S,hs,_,hS⟩ := h
  obtain ⟨T,ht,hT⟩ := small_targets r hr (k+1)
  let U := S.image ZMod.val ∪ (range (l+1)).image (n * ·)
  refine ⟨U ∪ T, ?_, fun x hx => ?_⟩
  · apply (card_union_le _ _).trans
    apply Nat.add_le_add _ ht
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans hs) (card_image_le.trans (card_range _).le)
  · by_cases hlt : x < k*n
    · obtain ⟨y,hy,he⟩ := hT x (hlt.trans_le hsmall)
      exact ⟨y,fun i => mem_union_right _ (hy i),he⟩
    obtain ⟨y,hy,he⟩ := hS x
    let a := ∑ i, (y i).val
    have ha : a ≤ x := by
      calc
        _ ≤ ∑ _ : Fin k, n := sum_le_sum fun i _ => (y i).val_lt.le
        _ = k*n := by simp
        _ ≤ x := le_of_not_gt hlt
    have heq : a ≡ x [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa [a] using he
    obtain ⟨j,hj⟩ := heq.dvd'
    have hbound : j ≤ l := by
      apply Nat.le_of_mul_le_mul_left _ hn
      rw [← hj, mul_comm n l]
      omega
    refine ⟨Fin.cons (n*j) (fun i => (y i).val),?_,?_⟩
    · intro i
      apply mem_union_left
      refine Fin.cases ?_ (fun u => ?_) i
      · exact mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨y u,hy u,rfl⟩)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact hj ▸ (Nat.sub_add_cancel ha)

/-- Allocate enough room for both the correction and small targets,
losing at most a factor two after taking the (k+1)-st power. -/
theorem allocate (k R : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ r : ℕ, R ≤ r ∧ 0 < r ∧
      8*(k+1)^2*r + ((k+1)*r+1) + (k+1)*r ≤ d ∧
      d^(k+1) ≤ 2*(8*(k+1)^2*r)^(k+1) := by
  let B := 8*(k+1)^2
  let L := B + 3*(k+1)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(R+L)*L,fun d hd => ?_⟩
  let r := d/L
  have hr : R+L ≤ r := (Nat.le_div_iff_mul_le hL).mpr hd
  have hlo : r*L ≤ d := Nat.div_mul_le_self d L
  have hhi : d < (r+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
  refine ⟨r,by omega,by omega,?_,?_⟩
  · change B*r + _ + _ ≤ d
    unfold L at hlo
    nlinarith
  · have hh : d ≤ (B+4*(k+1))*r := by
      unfold L at hr hhi
      nlinarith
    apply (Nat.pow_le_pow_left hh _).trans
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (power_slack B (4*(k+1)) (k+1) (by unfold B; nlinarith))

/-- The interval version, again for every sufficiently large budget.
Here k+1 is the number of stamps. -/
theorem postage_bound (hk : 0 < k) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ N : ℕ, 0 < N ∧ Stamps (k+1) d N ∧
      d^(k+1) ≤ 2048*k^2*(k+1)!*N := by
  obtain ⟨D,H⟩ := factorial_bound hk (b := 1) le_rfl (by decide)
  let B := 8*(k+1)^2
  obtain ⟨d₀,A⟩ := allocate k (D+k*(B+k)^k)
  refine ⟨d₀,fun d hd => ?_⟩
  obtain ⟨r,hR,hr,hbudget,hpow⟩ := A d hd
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨n,hn,hS,hsize⟩ := H (B*r) (le_trans (by omega : D ≤ r) (Nat.le_mul_of_pos_left _ hB))
  have hs : k*n ≤ r^(k+1) := by
    have hn' := (hS.counting hn).trans (Nat.choose_le_pow _ _)
    calc
      _ ≤ k * ((B+k)*r)^k := Nat.mul_le_mul_left _ (hn'.trans
        (Nat.pow_le_pow_left (by nlinarith [Nat.sub_le (B*r+k) 1]) _))
      _ = k * (B+k)^k * r^k := by rw [mul_pow, mul_assoc]
      _ ≤ r * r^k := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' _ _).symm
  obtain ⟨S,hc,h⟩ := integer_lift (l := (k+1)*r) hn hr hs hS
  refine ⟨(k+1)*r*n,by positivity,⟨S,hc.trans hbudget,h⟩,hpow.trans ?_⟩
  change 2*(B*r)^(k+1) ≤ _
  rw [pow_succ, Nat.factorial_succ]
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (B*r) hsize))
  unfold B
  exact le_of_eq (by ring)

end CirculantBases
