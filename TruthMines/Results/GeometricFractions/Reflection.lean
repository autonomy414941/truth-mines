module

public import TruthMines.Results.GeometricFractions.Projective

/-!
# Reflection of identities after specialization

A projective change with nonzero determinant preserves nonvanishing.
We also reflect proportionality after specializing the coefficient ring.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {K R I : Type} [Field K] [Infinite K] [CommRing R] [Fintype I] {d : I → ℕ}

private theorem Frame.points {A : Frame K} (ha : A.det ≠ 0) :
    {w | ∃ v, A.low v ≠ 0 ∧ A.low v * w = A.high v}.Infinite := by
  apply Set.infinite_of_finite_compl
  apply Set.Subsingleton.finite
  have good (w : K) (h : A.e - A.b * w ≠ 0) : ∃ v, A.low v ≠ 0 ∧ A.low v * w = A.high v := by
    refine ⟨(A.a*w-A.c)/(A.e-A.b*w),?_,?_⟩
    · have he : A.low ((A.a*w-A.c)/(A.e-A.b*w)) = A.det/(A.e-A.b*w) := by
        unfold Frame.low Frame.det
        field_simp
        ring
      rw [he]
      exact div_ne_zero ha h
    · unfold Frame.low Frame.high
      field_simp
      ring
  intro w hw z hz
  have he := not_not.mp (mt (good w) hw)
  have he' := not_not.mp (mt (good z) hz)
  have hb : A.b ≠ 0 := by
    intro hb
    simp [hb] at he
    simp [Frame.det,hb,he] at ha
  exact mul_left_cancel₀ hb ((sub_eq_zero.mp he).symm.trans (sub_eq_zero.mp he'))

theorem pull_reflect (f : R →+* K) (A : I → Frame R) (ha : ∀ i, ((A i).map f).det ≠ 0)
    {P Q : MvPolynomial I R} (hp : InBox d P) (hq : InBox d Q) {b c : K}
    (h : C b * MvPolynomial.map f (pull d A P) = C c * MvPolynomial.map f (pull d A Q)) :
    C b * MvPolynomial.map f P = C c * MvPolynomial.map f Q := by
  apply MvPolynomial.funext_set _ (fun i => Frame.points (ha i))
  intro w hw
  choose v hv he using fun i => hw i (Set.mem_univ _)
  have hh := congrArg (eval v) h
  simp only [map_mul,eval_C,eval_map] at hh ⊢
  change b * eval₂Hom f v _ = c * eval₂Hom f v _ at hh
  rw [eval_pull f A v w he hp,eval_pull f A v w he hq,mul_left_comm,mul_left_comm c] at hh
  exact mul_left_cancel₀ (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hv i)) hh

theorem pull_ne (A : I → Frame K) (ha : ∀ i, (A i).det ≠ 0)
    {P : MvPolynomial I K} (hp : InBox d P) (hne : P ≠ 0) : pull d A P ≠ 0 := by
  intro h
  have hh := pull_reflect (RingHom.id K) A ha hp hp (b := 1) (c := 0) (by simp [h])
  exact hne (by simpa [MvPolynomial.map_id] using hh)

end TruthMines.GeometricFractions
