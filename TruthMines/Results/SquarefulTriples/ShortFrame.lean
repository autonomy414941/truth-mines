module

public import TruthMines.Results.SquarefulTriples.Gram

/-!
# An elementary short-vector argument in rank three

Minimize the length of the first column and then the area spanned by
the first two. Apply the binary reduction inequality first to the first
two columns and then to the projections of the last two.
-/

@[expose] public section

namespace SquarefulTriples.Ternary

lemma reduce_binary {x y z : ℤ} (hx : 0 < x)
    (h : ∀ k : ℤ, x ≤ z + 2*k*y + k^2*x) : 3*x^2 ≤ 4*(x*z - y^2) := by
  let k := -((2*y+x)/(2*x))
  have hp : 0 < 2*x := by linarith
  have hr : |2*(y+k*x)| ≤ x := by
    unfold k
    rw [abs_le]
    constructor <;> linarith [Int.ediv_mul_le (2*y+x) hp.ne',
      Int.lt_ediv_add_one_mul_self (2*y+x) hp]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hs
  linear_combination 4*x * h k + hs

lemma hermite {x y n : ℤ} (hx : 0 < x) (hn : 0 < n)
    (h : 3*x^2 ≤ 4*y) (h' : 3*y^2 ≤ 4*(x*n^3)) : x < 2*n := by
  have hh := pow_le_pow_left₀ (by positivity) h 2
  have hh' : 27*x^4 ≤ 64*x*n^3 := by linear_combination 3*hh + 16*h'
  by_contra! hxn
  have hc := pow_le_pow_left₀ (by positivity) hxn 3
  have hp : 0 < n^3 := by positivity
  have hu : 64*n^3 < 27*x^3 := by linarith
  linarith [mul_lt_mul_of_pos_left hu hx]

variable {f : Form} {L : Ternary f} {p q r : Coord}

def First (L : Ternary f) (p q r : Coord) :=
  L.Frame p q r ∧ ∀ u v w, L.Frame u v w → f.eu p p ≤ f.eu u u

lemma First.bound (h : L.First p q r) : 3 * f.eu p p ^ 2 ≤ 4 * f.minor p q := by
  apply reduce_binary h.1.pos
  intro k
  have hl := h.2 _ _ _ (h.1.shear k).flip
  rw [f.eu_quad,f.eu_symm q p] at hl
  linarith

lemma First.positive (h : L.First p q r) : 0 < f.minor p q := by
  nlinarith [h.1.pos,h.bound]

theorem short (L : Ternary f) :
    ∃ p q r, L.Frame p q r ∧ |f.pairing p p| < 2*f.index := by
  have hfirst : ∃ p q r, L.First p q r := by
    obtain ⟨p,q,r,h,l⟩ := minimize L.framed (fun p _ _ => f.eu p p)
      (fun _ _ _ h => h.pos.le)
    exact ⟨p,q,r,h,l⟩
  obtain ⟨p,q,r,h,l⟩ := minimize hfirst (fun p q _ => f.minor p q)
    (fun _ _ _ h => h.positive.le)
  refine ⟨p,q,r,h.1,(f.eu_dom p).trans_lt (hermite h.1.pos f.index_pos h.bound ?_)⟩
  rw [← h.1.euclidean]
  apply reduce_binary h.positive
  intro k
  rw [← f.minor_move]
  exact l _ _ _ ⟨(h.1.shear_right k).swap,h.2⟩

end SquarefulTriples.Ternary
