module

public import TruthMines.Results.JacobianIntermediate.Separation

/-!
# A vertical fraction with constant initial ratios cannot have strictly positive weight
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {A B : Polynomial K} {z c : K}

variable [CharZero K] [IsAlgClosed K]

theorem detected_root (h : IsPlanarKellerPair P Q) (hf : F≠0) (vf : Vertical P F)
    (hn : ¬IsUnit F) : ∃ (L : Lens P Q) (z : K), (L.initial F).eval z=0 := by
  obtain ⟨E,hi,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn hf
  obtain ⟨c,hc⟩ := (vf.of_dvd hd).component hi
  obtain ⟨L,i,hs,hp⟩ := detect h hi.not_isUnit hc
  have hj := Polynomial.natDegree_le_of_dvd (L.init_dvd hd hf) (L.init_ne hf)
  rw [L.initial_eq hs] at hj
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (L.initial F)
    (Polynomial.natDegree_pos_iff_degree_pos.mp (hp.trans_le hj)).ne'
  exact ⟨L,z,hz⟩

/-- If the initial ratio is a scalar at every chart, the reduced
numerator and denominator are units. In particular their weights agree. -/
theorem vertical_obstruction (h : IsPlanarKellerPair P Q) (hf : F≠0) (hg : G≠0)
    (vf : Vertical P F) (vg : Vertical P G)
    (hp : ∀ L : Lens P Q, L.wt G < L.wt F ∧
      ∃ c : K, c≠0 ∧ L.initial F=Polynomial.C c*L.initial G) : False := by
  obtain ⟨X,Y,D,hr,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors F hf G
  have hx := right_ne_zero_of_mul hf
  have hy := right_ne_zero_of_mul hg
  have hd := left_ne_zero_of_mul hf
  have vx := vf.of_dvd (dvd_mul_left X D)
  have vy := vg.of_dvd (dvd_mul_left Y D)
  have hz (L : Lens P Q) (z : K) : (L.initial X).eval z=0 ↔ (L.initial Y).eval z=0 := by
    obtain ⟨c,hc,he⟩ := (hp L).2
    rw [L.init_mul hd hx,L.init_mul hd hy,mul_left_comm (Polynomial.C c)] at he
    rw [mul_left_cancel₀ (L.init_ne hd) he,Polynomial.eval_mul,Polynomial.eval_C,
      mul_eq_zero,or_iff_right hc]
  have ux : IsUnit X := by
    by_contra hu
    obtain ⟨L,z,he⟩ := detected_root h hx vx hu
    exact separated h L hx hy vx vy hr he ((hz L z).mp he)
  have uy : IsUnit Y := by
    by_contra hu
    obtain ⟨L,z,he⟩ := detected_root h hy vy hu
    exact separated h L hx hy vx vy hr ((hz L z).mpr he) he
  obtain ⟨L⟩ := has_lens h
  have ht := (hp L).1
  rw [L.wt_mul hd hx,L.wt_mul hd hy,L.unit_wt ux,L.unit_wt uy] at ht
  exact lt_irrefl _ ht

end
end TruthMines.JacobianIntermediate
