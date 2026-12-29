module

public import TruthMines.Results.SquarefulTriples.Perpendicular

/-!
# An integral null vector in a basis

The complement of a positive unit has square discriminant. For a
negative unit, binary reduction produces a perpendicular positive unit.
-/

@[expose] public section

namespace SquarefulTriples.Ternary

lemma small_multiple {x n : ℤ} (hn : 0 < n) (hd : n ∣ x) (h : |x| < 2*n) :
    x = 0 ∨ x = n ∨ x = -n := by
  obtain ⟨k,rfl⟩ := hd
  rw [abs_mul,abs_of_pos hn,mul_comm 2] at h
  have := abs_lt.mp ((mul_lt_mul_iff_right₀ hn).mp h)
  have : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases this with h|h|h <;> simp [h]

variable {f : Form} {L : Ternary f} {p q r : Coord}

def Null (L : Ternary f) := ∃ p q r, L.Frame p q r ∧ f.pairing p p = 0

lemma Frame.null_lin (h : L.Frame p q r) {u v : ℤ} (hv : v ≠ 0)
    (he : f.pairing (q.lin r u v) (q.lin r u v) = 0) : L.Null := by
  let g : ℤ := Int.gcd u v
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left u v
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right u v
  have hg : g ≠ 0 := by intro eg; apply hv; rw [hb,show (Int.gcd u v : ℤ) = 0 from eg,zero_mul]
  have hid : a * Int.gcdA u v - b * (-Int.gcdB u v) = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_one,show g = (Int.gcd u v : ℤ) from rfl,mul_sub,← mul_assoc,← mul_assoc _ b,← ha,← hb]
    rw [Int.gcd_eq_gcd_ab]
    ring
  refine ⟨_,_,_,(h.transform (by rw [hid,one_pow] :
    (a * Int.gcdA u v - b * (-Int.gcdB u v)) ^ 2 = 1)).flip,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hg)
  change u = g*a at ha
  change v = g*b at hb
  rw [f.pairing_quad,ha,hb] at he
  rw [f.pairing_quad]
  unfold g at he ⊢
  linear_combination he

lemma Perp.pos_null (h : L.Perp p q r 1) : L.Null := by
  by_cases hz : f.pairing q q = 0
  · exact ⟨_,_,_,h.toFrame.flip,hz⟩
  apply h.toFrame.null_lin (u := f.pairing q r + f.index) (neg_ne_zero.mpr hz)
  rw [f.pairing_quad]
  linear_combination f.pairing q q * h.det₂

lemma Perp.neg_null (h : L.Perp p q r (-1)) : L.Null := by
  have hne : ∃ a b c, L.Perp a b c (-1) := ⟨p,q,r,h⟩
  obtain ⟨a,b,c,h',hl⟩ := minimize hne (fun _ q _ => f.pairing q q)
    (fun _ _ _ h => h.positive.le)
  have he : 3 * f.pairing b b ^ 2 ≤ 4 * (f.pairing b b * f.pairing c c -
      f.pairing b c ^ 2) := by
    apply reduce_binary h'.positive
    intro k
    have hu := hl _ _ _ (h'.shear k)
    rw [f.pairing_quad,f.pairing_symm c b] at hu
    linarith
  rw [h'.det₂] at he
  have hp := h'.positive
  have ht : |f.pairing b b| < 2*f.index := by
    rw [abs_of_pos hp]
    nlinarith [f.index_pos]
  have hb : f.pairing b b = f.index := by
    have := small_multiple f.index_pos (L.integral h'.mid h'.mid) ht
    have := f.index_pos
    omega
  refine ⟨_,_,_,(h'.toFrame.shear 1).flip,?_⟩
  rw [f.pairing_quad,hb,h'.norm,f.pairing_symm b a,h'.lzero]
  ring

theorem null (L : Ternary f) : L.Null := by
  obtain ⟨p,q,r,h,hp⟩ := L.short
  rcases small_multiple f.index_pos (L.integral h.left h.left) hp with he|he|he
  · exact ⟨_,_,_,h,he⟩
  · obtain ⟨_,_,h'⟩ := h.perp (e := 1) (by norm_num) (by rw [one_mul,he])
    exact h'.pos_null
  · obtain ⟨_,_,h'⟩ := h.perp (e := -1) (by norm_num) (by rw [neg_one_mul,he])
    exact h'.neg_null

end SquarefulTriples.Ternary
