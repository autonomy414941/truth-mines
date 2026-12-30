module

public import TruthMines.Results.JacobianDegreeColumn.End
public import TruthMines.Results.JacobianDegreeColumn.Transition


/-!
# Descent in the Laurent charts
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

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

/-- A collection of vertices closed under both changes of chart.
The terminal condition rules out a constant bracket on the last faces. -/
structure Barrier (K : Type*) [Field K] (m n : ℕ) where
  keep : ℕ → ℕ → ℤ → ℤ → LaurentPolyY K → LaurentPolyY K → Prop
  positive : ∀ {j b r s P Q}, keep j b r s P Q → 0 < j ∧ 0 < b
  terminal : ∀ {j b r s P Q}, keep j b r s P Q →
    (((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j) → False
  slide : ∀ {j b r s P Q d} {t : K}, keep j b r s P Q →
    0 < 1*((b : ℤ)-j)+d*b →
    Corner 1 d (m*((b : ℤ)-j)) (m*b) (shearAut (-d) t P) →
    keep j b 1 d (shearAut (-d) t P) (shearAut (-d) t Q)
  step : ∀ {j b : ℕ} {r s P Q} {R D E k : ℕ} {u : ℤ} {B : Polynomial K} {z : K},
    Vertex r s ((b : ℤ)-j) b m n P Q → keep j b r s P Q →
    Chart R u D m n P Q B → (R : ℤ)+u = E →
    B.natDegree = b → D+R*j = E*b → B.rootMultiplicity z = k →
    D < E*k → k < b → Route R E D b k z →
      ∃ l a c, ∃ U V : LaurentPolyY K, keep l k a c U V ∧
        Vertex a c ((k : ℤ)-l) k m n U V

variable [CharZero K] [IsAlgClosed K]

/-- Every outgoing face either lowers the vertex height or clears the
whole edge at a strictly smaller integral slope. -/
private theorem Barrier.advance (A : Barrier K m n) (hA : A.keep j b r s P Q)
    (v : Vertex r s ((b : ℤ)-j) b m n P Q) (hu : r+s ≤ (u : ℤ)*r) :
    ∃ k w l r' s', ∃ U V : LaurentPolyY K, (k < b ∨ k = b ∧ w < u) ∧
      A.keep l k r' s' U V ∧
      Vertex r' s' ((k : ℤ)-l) k m n U V ∧ r'+s' ≤ (w : ℤ)*r' := by
  obtain ⟨hj,hb⟩ := A.positive hA
  obtain ⟨r',s',ht,F⟩ := v.next hb
  generalize hw : r'*((b : ℤ)-j)+s'*b = d at F
  have eq : d+r'*j = (r'+s')*b := by rw [← hw]; ring
  obtain ⟨hd,he⟩ := F.positive hj hb eq
  have gap : r'+s' < ((m : ℤ)+n)*d := by
    apply lt_of_le_of_ne F.limit.1
    intro hx
    exact A.terminal hA (terminal_dvd v.pair.idx.lower hb F.hr hx.symm eq (F.limit.2 hx.symm))
  obtain ⟨B,h,hdeg,h₀⟩ := F.chart hd he gap
  obtain ⟨R,rfl⟩ := Int.eq_ofNat_of_zero_le F.hr.le
  obtain ⟨D,rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  obtain ⟨E,hE⟩ := Int.eq_ofNat_of_zero_le he.le
  have hR : 0 < R := by exact_mod_cast h.hr
  have hdiv : D+R*j = E*b := by rw [hE] at eq; exact_mod_cast eq
  have hlt : D < E*b := by rw [← hdiv]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hR hj)
  obtain ⟨z,hz,hroute⟩ := h.pick hE hdeg h₀ hlt
  rcases (mult_le h.hb z).trans_eq hdeg |>.lt_or_eq with hk|hk
  · obtain ⟨l,a,c,U,V,hA',v'⟩ := A.step v hA h hE hdeg hdiv rfl hz hk hroute
    exact ⟨_,_,l,a,c,U,V,.inl hk,hA',v',slope_cap v'.hr c⟩
  have hne : z ≠ 0 := by rintro rfl; exact h₀.ne hk
  rw [hk] at hroute
  obtain rfl := hroute.full hR hb hne
  rw [← hw] at h
  obtain ⟨t,v',hc⟩ := h.clear hdeg hk
  exact ⟨b,(1+s').toNat,j,1,s',_,_,.inr ⟨rfl,smaller_cap v.hr he ht hu⟩,
    A.slide hA h.hd hc,v',slope_cap v'.hr s'⟩

theorem Barrier.excludes (A : Barrier K m n) {j b u : ℕ} {r s : ℤ} {P Q : LaurentPolyY K}
    (hA : A.keep j b r s P Q)
    (v : Vertex r s ((b : ℤ)-j) b m n P Q) (hu : r+s ≤ (u : ℤ)*r) : False := by
  obtain ⟨k,w,l,r',s',U,V,lt,hA',v',hw⟩ := A.advance hA v hu
  exact Barrier.excludes A hA' v' hw
termination_by (b,u)
decreasing_by
  rcases lt with hl|⟨rfl,hl⟩
  · exact Prod.Lex.left _ _ hl
  exact Prod.Lex.right _ hl

/-- The finite invariant for the even column uses the same descent as the
unbounded degree argument. Only this instance tracks the F11 support. -/
def columnBarrier (hm : 2 ≤ m) (he : Even m) (hn : n+1 = 3*m) : Barrier K m n where
  keep j b r s P Q := marked j b = true ∧ Guard j b r s m P Q
  positive h := by
    obtain ⟨hj,-,hb,-⟩ := marked_bounds h.1
    exact ⟨hj,hb⟩
  terminal h := no_end h.1 hm he hn
  slide h hd hc := ⟨h.1,h.2.translate hd hc⟩
  step v h F hE hb hw hz hk hl hroute := by
    obtain ⟨l,a,c,U,V,mk,mg,hv⟩ := transition he hn v h.2 h.1 F hE hb hw hz hk hl hroute
    exact ⟨l,a,c,U,V,⟨mk,mg⟩,hv⟩

theorem descend {j b u : ℕ} {r s : ℤ} {P Q : LaurentPolyY K}
    (he : Even m) (hn : n+1 = 3*m)
    (mk : marked j b = true) (mg : Guard j b r s m P Q)
    (v : Vertex r s ((b : ℤ)-j) b m n P Q) (hu : r+s ≤ (u : ℤ)*r) : False :=
  (columnBarrier v.pair.idx.lower he hn).excludes ⟨mk,mg⟩ v hu

end
end TruthMines.JacobianDegreeColumn
