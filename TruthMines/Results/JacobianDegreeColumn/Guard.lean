module

public import TruthMines.Results.JacobianDegreeColumn.LastFace
public import TruthMines.Results.JacobianDegreeColumn.Vertex


/-!
# Protecting the ordinary polynomial support at the exceptional vertex
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {m n : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}
variable {j b : ℕ}

/-- At (7,21) we retain the incoming half-plane. At slope zero the
first component must have just the tip on its last column. -/
def Guard (j b : ℕ) (r s : ℤ) (m : ℕ) (P Q : LaurentPolyY K) : Prop :=
  j = 14 → b = 21 → IsPolynomialSupport P ∧ IsPolynomialSupport Q ∧
    (0 < s ∨ s = 0 ∧ Corner r s (m*7) (m*21) P)

/-- The only full-height translations at this vertex have nonnegative exponent. -/
theorem Guard.translate {t : K} (h : Guard j b r s m P Q)
    (hw : 0 < 1*((b : ℤ)-j)+d*b)
    (hc : Corner 1 d (m*((b : ℤ)-j)) (m*b) (shearAut (-d) t P)) :
    Guard j b 1 d m (shearAut (-d) t P) (shearAut (-d) t Q) := by
  rintro rfl rfl
  obtain ⟨hp,hq,-⟩ := h rfl rfl
  have hn : 0 ≤ d := by omega
  refine ⟨shear_poly hp (by omega) t,shear_poly hq (by omega) t,?_⟩
  rcases hn.eq_or_lt with hz|hz
  · exact .inr ⟨hz.symm,hc⟩
  exact .inl hz

private theorem last_column (hr : 0 < r) (hs : 0 ≤ s)
    (hp : Bottom r s (m*7) (m*21) P) (hw : Bound 7 (-2) (m*7) P)
    (p : ℤ × ℕ) (hx : p ∈ P.coeff.support) : p.1 ≤ m*7 := by
  have h₁ := hp.bound p hx
  have h₂ := hw p hx
  unfold weight at h₁ h₂
  rcases le_or_gt p.2 (m*21) with hl|hl
  · omega
  apply le_of_mul_le_mul_left _ hr
  exact le_of_add_le_add_right (le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl.le) hs) _) h₁)

private theorem top_row (hp : Bottom r s (m*7) (m*21) P)
    (hs : 0 < s ∨ s = 0 ∧ Corner r s (m*7) (m*21) P)
    (p : ℤ × ℕ) (hx : p ∈ P.coeff.support) (he : p.1 = m*7) : p.2 ≤ m*21 := by
  by_contra! hl
  rcases hs with hs|⟨hs,hc⟩
  · have h := hp.bound p hx
    rw [weight,he] at h
    exact (not_lt_of_ge h) (add_lt_add_right (mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hl) hs) _)
  have h := hc.strict p hx (fun hp => hl.ne (congrArg Prod.snd hp.symm))
  rw [weight,he,hs,zero_mul,zero_mul] at h
  exact lt_irrefl _ h

private theorem degree_column (hr : 0 < r) (hs : 0 ≤ s)
    (hq : Bottom r s (n*7) (n*21) Q) (hw : Bound 7 (-2) (n*7) Q) :
    MvPolynomial.degreeOf 0 (toPoly Q) = 7*n := by
  apply le_antisymm
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro p hp
    rw [MvPolynomial.mem_support_iff,coeff_to_point,← Finsupp.mem_support_iff] at hp
    have h := last_column hr hs hq hw _ hp
    dsimp at h
    omega
  have hx : xyExp (n*7) (n*21) ∈ (toPoly Q).support := by
    rw [MvPolynomial.mem_support_iff,← coeffXY,coeffXY_toPoly,Nat.cast_mul]
    exact hq.tip
  have hl := MvPolynomial.le_degreeOf_of_mem_support 0 hx
  rwa [xyExp_zero,mul_comm n 7] at hl

/-- The two supporting lines supply the global hypotheses, and the orbit
of the nonzero root supplies the entire weighted face. -/
theorem forbidden [CharZero K] {z : K} (he : Even m) (hn : n+1 = 3*m)
    (v : Vertex r s 7 21 m n P Q)
    (hg : Guard 14 21 r s m P Q) (h : Chart (↑(7 : ℕ)) (-2) 7 m n P Q B)
    (hb : B.natDegree = 21) (hz : z ≠ 0) (hk : B.rootMultiplicity z = 3) : False := by
  obtain ⟨hp,hq,hs⟩ := hg rfl rfl
  have hs' : 0 ≤ s := hs.elim (fun h => h.le) (fun h => h.1.ge)
  obtain ⟨a,ha,hc⟩ := h.exhaust hb hz hk
  have hh : Profile (toPoly P) m (z^7) a := by
    refine ⟨?_,hc⟩
    intro p hu
    rw [MvPolynomial.mem_support_iff,coeff_to_point,← Finsupp.mem_support_iff] at hu
    have h₁ := last_column v.hr hs' v.p h.bp _ hu
    have h₂ := h.bp _ hu
    have h₃ := top_row v.p hs _ hu
    simp only [weight, Nat.cast_ofNat] at h₁ h₂ h₃
    omega
  have hq' := degree_column v.hr hs' v.q h.bq
  apply exclude_even_F11 h.pair.idx.lower he hn (pow_ne_zero 7 hz) ha hh hq'
  obtain ⟨a,ha,hj⟩ := h.pair.unit
  refine ⟨Units.mk0 a ha,?_⟩
  rw [jacobianBracket_toPoly hp hq,hj,← ofPoly_C,toPoly_ofPoly]
  rfl

end
end TruthMines.JacobianDegreeColumn
