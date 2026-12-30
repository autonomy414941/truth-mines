module

public import TruthMines.Results.JacobianDegreeColumn.AxisEdge


/-!
# Descent through axis vertices
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {m n b g : ℕ} {r₀ s₀ r s : ℤ} {P Q : LaurentPolyY K}
variable [CharZero K] [IsAlgClosed K]

/-- A numerator greater than one makes the basic weight strictly greater
than the height, precluding the divisibility for any proper root. -/
theorem Axis.clear_step (h : Axis g r₀ s₀ b m n P Q)
    (f : Edge r s (s*b) b m n P Q) (hs : 1 < s) :
    r = 1 ∧ ∃ U V : LaurentPolyY K, Axis g 1 s b m n U V := by
  have hpos : 0 < s := by omega
  have hr := f.hr
  have hb := h.height
  have hd : 0 < s*b := mul_pos hpos (by omega)
  obtain ⟨B,w,hdeg,h₀⟩ := f.chart hd (by omega) (f.axis_gap hb hpos)
  obtain ⟨R,rfl⟩ := Int.eq_ofNat_of_zero_le hr.le
  obtain ⟨S,rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  have hR : 0 < R := by omega
  have hs' : 1 < S := by omega
  have hw : Chart R S (↑(S*b : ℕ)) m n P Q B := by rw [Nat.cast_mul]; exact w
  have he : (R : ℤ)+S = ↑(R+S : ℕ) := by simp
  have hlt : S*b < (R+S)*b :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_left hR) hb
  obtain ⟨z,hz,ht⟩ := hw.pick he hdeg h₀ hlt
  have hk : B.rootMultiplicity z = b := by
    apply ((mult_le w.hb z).trans_eq hdeg).eq_or_lt.resolve_right
    intro hl
    have hh := (hw.proper he hdeg (j := b) (by ring) hz hl).1
    exact Nat.not_dvd_of_pos_of_lt hb
      (by simpa using Nat.mul_lt_mul_of_pos_right hs' hb) hh
  rw [hk] at ht
  have hn : z ≠ 0 := by rintro rfl; exact h₀.ne hk
  obtain rfl := ht.full hR hb hn
  have w' : Chart 1 S (1*0+(S : ℤ)*b) m n P Q B := by simpa using w
  obtain ⟨t,v,-⟩ := w'.clear hdeg hk
  exact ⟨rfl,_,_,h.poly.translate hpos.le t,v,hb,h.small,h.avoid⟩

private theorem axis_advance {u : ℕ} (h : Axis g r₀ s₀ b m n P Q)
    (hc : r₀+s₀ ≤ (u : ℤ)*r₀) :
    ∃ k w s', ∃ U V : LaurentPolyY K, (k < b ∨ k = b ∧ w < u) ∧
      Axis g 1 s' k m n U V ∧ 1+s' ≤ (w : ℤ)*1 := by
  obtain ⟨r,s,ht,f⟩ := h.vertex.next h.height
  rw [mul_zero,zero_add] at f
  have hr := f.hr
  have hd := (f.positive h.height h.height (by ring)).1
  have hs : 0 < s := by
    by_contra! hz
    exact hd.not_ge (mul_nonpos_of_nonpos_of_nonneg hz (by omega))
  rcases (show 1 ≤ s by omega).eq_or_lt with h₁|h₁
  · subst s
    obtain ⟨k,U,V,hk,H⟩ := h.swap_step f
    refine ⟨k,_,r,U,V,?_,H,slope_cap H.vertex.hr r⟩
    rcases (show 1 ≤ r by omega).eq_or_lt with h₂|h₂
    · subst r
      rw [one_mul] at hk
      exact .inr ⟨by omega,smaller_cap h.vertex.hr (by decide) ht hc⟩
    have hpos : 0 < (k : ℤ) := by exact_mod_cast H.height
    have hh := mul_lt_mul_of_pos_right h₂ hpos
    rw [one_mul,hk] at hh
    exact .inl (by omega)
  obtain ⟨rfl,U,V,H⟩ := h.clear_step f h₁
  exact ⟨b,_,s,U,V,.inr ⟨rfl,smaller_cap h.vertex.hr (by omega) ht hc⟩,H,
    slope_cap H.vertex.hr s⟩

theorem no_axis {b u : ℕ} {r s : ℤ} {P Q : LaurentPolyY K}
    (h : Axis g r s b m n P Q) (hc : r+s ≤ (u : ℤ)*r) : False := by
  obtain ⟨k,w,s',U,V,lt,h',hc'⟩ := axis_advance h hc
  exact no_axis h' hc'
termination_by (b,u)
decreasing_by
  rcases lt with hl|⟨rfl,hl⟩
  · exact Prod.Lex.left _ _ hl
  exact Prod.Lex.right _ hl

end
end TruthMines.JacobianDegreeColumn
