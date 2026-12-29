module

public import TruthMines.Results.SquarefulTriples.Ternary

/-!
# Changes of basis preserving the index
-/

@[expose] public section

namespace SquarefulTriples.Ternary

variable {f : Form} {L : Ternary f} {p q r : Coord}

structure Frame (L : Ternary f) (p q r : Coord) : Prop where
  left : L.mem p
  mid : L.mem q
  right : L.mem r
  det : p.vol q r ^ 2 = f.index ^ 2

lemma framed (L : Ternary f) : ∃ p q r, L.Frame p q r := by
  obtain ⟨p,q,r,hp,hq,hr,h⟩ := L.exists_basis
  exact ⟨p,q,r,hp,hq,hr,h⟩

namespace Frame

variable (h : L.Frame p q r)
include h

lemma pos : 0 < f.eu p p := by
  apply f.eu_pos p q r
  intro hz
  have := h.det
  rw [hz] at this
  nlinarith [f.index_pos]

lemma swap : L.Frame p r q :=
  ⟨h.left,h.right,h.mid,by rw [Coord.vol_swap,neg_sq,h.det]⟩

lemma flip : L.Frame q p r :=
  ⟨h.mid,h.left,h.right,by rw [Coord.vol_flip,neg_sq,h.det]⟩

lemma roll : L.Frame r p q :=
  ⟨h.right,h.left,h.mid,by rw [Coord.vol_roll,h.det]⟩

lemma transform {a b c d : ℤ} (he : (a*d-b*c)^2 = 1) :
    L.Frame p (q.lin r a b) (q.lin r c d) :=
  ⟨h.left,L.combine h.mid h.right _ _,L.combine h.mid h.right _ _,
    by rw [Coord.vol_pair,mul_pow,he,one_mul,h.det]⟩

lemma shear (k : ℤ) : L.Frame p (q.lin p 1 k) r :=
  ⟨h.left,L.combine h.mid h.left _ _,h.right,
    by rw [Coord.vol_lin,show p.vol p r = 0 by unfold Coord.vol; ring,mul_zero,
      add_zero,one_mul,h.det]⟩

lemma shear_right (k : ℤ) : L.Frame p q (r.lin q 1 k) := by
  simpa only [show q.lin r 1 0 = q by ext <;> simp [Coord.lin],
    show q.lin r k 1 = r.lin q 1 k by ext <;> simp [Coord.lin,add_comm]] using
      h.transform (a := 1) (b := 0) (c := k) (d := 1) (by norm_num)

end Frame

/-- Minimize a nonnegative integer on a nonempty family of frames. -/
lemma minimize {P : Coord → Coord → Coord → Prop} (hne : ∃ p q r, P p q r)
    (F : Coord → Coord → Coord → ℤ) (hn : ∀ p q r, P p q r → 0 ≤ F p q r) :
    ∃ p q r, P p q r ∧ ∀ u v w, P u v w → F p q r ≤ F u v w := by
  classical
  have h : ∃ n : ℕ, ∃ p q r, P p q r ∧ (F p q r).toNat = n := by
    obtain ⟨p,q,r,h⟩ := hne
    exact ⟨_,p,q,r,h,rfl⟩
  obtain ⟨p,q,r,hp,hf⟩ := Nat.find_spec h
  refine ⟨p,q,r,hp,?_⟩
  intro u v w hu
  have hl := Nat.find_min' h (show ∃ a b c, P a b c ∧ (F a b c).toNat = (F u v w).toNat
    from ⟨u,v,w,hu,rfl⟩)
  have := hn u v w hu
  omega

end SquarefulTriples.Ternary
