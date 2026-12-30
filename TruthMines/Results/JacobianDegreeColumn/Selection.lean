module

public import TruthMines.Results.JacobianDegreeColumn.Weights
public import TruthMines.Results.JacobianDegreeColumn.Roots


/-!
# Selecting a root and excluding improper weight ratios
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] [IsAlgClosed K]
variable {s : ℤ} {m n j b R E D : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}

/-- The alternatives provide precisely the lattice bounds for the two changes of chart. -/
def Route (R E D b k : ℕ) (z : K) : Prop :=
  (z = 0 ∧ (E ≤ D ∨ b % R ≠ 0) ∧ R ∣ b-k) ∨
  (z ≠ 0 ∧ R*k ≤ b ∧ E*(b % R) < D)

theorem Chart.pick (h : Chart R s D m n P Q B) (he : (R : ℤ)+s = E)
    (hb : B.natDegree = b) (h₀ : B.rootMultiplicity 0 < b) (hw : D < E*b) :
    ∃ z : K, D < E * B.rootMultiplicity z ∧ Route R E D b (B.rootMultiplicity z) z := by
  obtain ⟨T,c,ht,-⟩ := h.aux
  rw [he] at ht
  have hd : 0 < D := by exact_mod_cast h.hd
  have hdiv := h.zero_spacing
  rw [hb] at hdiv
  by_cases hhigh : D < E * B.rootMultiplicity 0
  · by_cases hh : E ≤ D ∨ b % R ≠ 0
    · exact ⟨0,hhigh,.inl ⟨rfl,hh,hdiv⟩⟩
    push Not at hh
    obtain ⟨z,hz,hr⟩ := other_root h.hb (h₀.trans_eq hb.symm)
    have hp := (Polynomial.rootMultiplicity_pos h.hb).mpr hr
    have hz' := h.cost hz
    rw [hb] at hz'
    exact ⟨z,hh.1.trans_le (Nat.le_mul_of_pos_right E hp),.inr
      ⟨hz,hz',by rw [hh.2,mul_zero]; exact hd⟩⟩
  have hl : E * B.rootMultiplicity 0 < D := by
    apply lt_of_le_of_ne (not_lt.mp hhigh)
    intro hw'
    have hp : 0 < B.rootMultiplicity 0 := Nat.pos_of_mul_pos_left (hw'.symm ▸ hd)
    exact (ht.root ((Polynomial.rootMultiplicity_pos h.hb).mp hp)).2 (by exact_mod_cast hw')
  have hmod : b % R ≤ B.rootMultiplicity 0 := by
    have hh : B.rootMultiplicity 0 % R = b % R := (Nat.modEq_iff_dvd' h₀.le).mpr hdiv
    rw [← hh]
    exact Nat.mod_le _ _
  obtain ⟨z,hz⟩ := ht.high (by rw [hb]; exact_mod_cast hw.le)
  have hh : D < E * B.rootMultiplicity z := by exact_mod_cast hz
  have hne : z ≠ 0 := by rintro rfl; exact hhigh hh
  have hcost := h.cost hne
  rw [hb] at hcost
  exact ⟨z,hh,.inr ⟨hne,hcost,lt_of_le_of_lt (Nat.mul_le_mul_left E hmod) hl⟩⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Route.full {z : K} (h : Route R E D b b z)
    (hr : 0 < R) (hb : 0 < b) (hz : z ≠ 0) : R = 1 := by
  rcases h with ⟨hz',-⟩ | ⟨-,hc,-⟩
  · exact (hz hz').elim
  have : R ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) hb
  omega

/-- For a proper root the forced degree of every solution and the exponent
of the top Laurent monomial give two divisibility restrictions. -/
theorem Chart.proper {z : K} (h : Chart R s D m n P Q B) (he : (R : ℤ)+s = E)
    (hb : B.natDegree = b) (hw : D+R*j = E*b)
    (hz : D < E * B.rootMultiplicity z) (hl : B.rootMultiplicity z < b) :
    D ∣ j ∧ ¬D ∣ E := by
  obtain ⟨T,c,ht,hgap⟩ := h.aux
  rw [he] at ht
  have hp := Nat.pos_of_mul_pos_left (Nat.zero_le D |>.trans_lt hz)
  have root := (Polynomial.rootMultiplicity_pos h.hb).mp hp
  rw [← hb] at hl
  refine ⟨?_,?_⟩
  · have hdeg := ht.degree (hp.trans hl) (ht.two root hl)
    rw [hb] at hdeg
    have hw' : (D : ℤ)+R*j = (E : ℤ)*b := by exact_mod_cast hw
    obtain ⟨q,hq⟩ := hgap
    rw [← Int.natCast_dvd_natCast]
    refine ⟨q, mul_left_cancel₀ h.hr.ne' ?_⟩
    linear_combination hw' - hdeg + (D : ℤ) * hq
  rintro ⟨k,hk⟩
  exact ht.no_multiple root hl k (by exact_mod_cast hk)

end
end TruthMines.JacobianDegreeColumn
