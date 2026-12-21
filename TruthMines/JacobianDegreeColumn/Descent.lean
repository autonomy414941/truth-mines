import TruthMines.JacobianDegreeColumn.End
import TruthMines.JacobianDegreeColumn.Transition

/-!
# Descent in the Laurent charts
-/

set_option autoImplicit false

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture JacobianConjecture.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s : ℤ} {m n j b u : ℕ} {P Q : LaurentPolyY K}

theorem slope_cap (hr : 0 < r) (s : ℤ) : r+s ≤ ((r+s).toNat : ℤ)*r := by
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ r by omega)
    (show 0 ≤ ((r+s).toNat : ℤ) by omega)
  rw [mul_one] at h
  omega

theorem smaller_cap {r₀ s₀ : ℤ} (hr₀ : 0 < r₀) (hs : 0 < 1+s)
    (ht : r₀*s < s₀*1) (hc : r₀+s₀ ≤ (u : ℤ)*r₀) : (1+s).toNat < u := by
  have h : 1+s < (u : ℤ) := by
    apply lt_of_mul_lt_mul_right _ hr₀.le
    linarith
  omega

variable [CharZero K] [IsAlgClosed K]

/-- Every outgoing face either lowers the vertex height or clears the
whole edge at a strictly smaller integral slope. -/
private theorem advance (mk : marked j b = true) (mg : Guard j b r s m P Q)
    (v : Vertex r s ((b : ℤ)-j) b m n P Q) (hu : r+s ≤ (u : ℤ)*r) :
    ∃ k w l r' s', ∃ U V : LaurentPolyY K, (k < b ∨ k = b ∧ w < u) ∧
      marked l k = true ∧ Guard l k r' s' m U V ∧
      Vertex r' s' ((k : ℤ)-l) k m n U V ∧ r'+s' ≤ (w : ℤ)*r' := by
  obtain ⟨hj,-,hb,-⟩ := marked_bounds mk
  obtain ⟨r',s',ht,F⟩ := v.next hb
  generalize hw : r'*((b : ℤ)-j)+s'*b = d at F
  have eq : d+r'*j = (r'+s')*b := by rw [← hw]; ring
  obtain ⟨hd,he⟩ := F.positive hj hb eq
  have gap : r'+s' < ((m : ℤ)+n)*d := by
    apply lt_of_le_of_ne F.limit.1
    intro hx
    exact no_end mk v.pair.idx.lower v.pair.ev v.pair.idx.rel F.hr hx.symm eq
      (F.limit.2 hx.symm)
  obtain ⟨B,h,hdeg,h₀⟩ := F.chart hd he gap
  obtain ⟨R,rfl⟩ := Int.eq_ofNat_of_zero_le F.hr.le
  obtain ⟨D,rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  obtain ⟨E,hE⟩ := Int.eq_ofNat_of_zero_le he.le
  have hR : 0 < R := by exact_mod_cast h.hr
  have hdiv : D+R*j = E*b := by rw [hE] at eq; exact_mod_cast eq
  have hlt : D < E*b := by rw [← hdiv]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hR hj)
  obtain ⟨z,hz,hroute⟩ := h.pick hE hdeg h₀ hlt
  rcases (mult_le h.hb z).trans_eq hdeg |>.lt_or_eq with hk|hk
  · obtain ⟨l,a,c,U,V,mk',mg',v'⟩ := transition v mg mk h hE hdeg hdiv rfl hz hk hroute
    exact ⟨_,_,l,a,c,U,V,.inl hk,mk',mg',v',slope_cap v'.hr c⟩
  have hne : z ≠ 0 := by rintro rfl; exact h₀.ne hk
  rw [hk] at hroute
  obtain rfl := hroute.full hR hb hne
  rw [← hw] at h
  obtain ⟨t,v',hc⟩ := h.clear hdeg hk
  exact ⟨b,(1+s').toNat,j,1,s',_,_,.inr ⟨rfl,smaller_cap v.hr he ht hu⟩,
    mk,mg.translate h.hd hc,v',slope_cap v'.hr s'⟩

theorem descend {j b u : ℕ} {r s : ℤ} {P Q : LaurentPolyY K}
    (mk : marked j b = true) (mg : Guard j b r s m P Q)
    (v : Vertex r s ((b : ℤ)-j) b m n P Q) (hu : r+s ≤ (u : ℤ)*r) : False := by
  obtain ⟨k,w,l,r',s',U,V,lt,mk',mg',v',hw⟩ := advance mk mg v hu
  exact descend mk' mg' v' hw
termination_by (b,u)
decreasing_by
  rcases lt with hl|⟨rfl,hl⟩
  · exact Prod.Lex.left _ _ hl
  exact Prod.Lex.right _ hl

end
end TruthMines.JacobianDegreeColumn
