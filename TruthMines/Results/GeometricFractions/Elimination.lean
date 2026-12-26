module

public import TruthMines.Results.GeometricFractions.Box

/-!
# Eliminating a leading term

Choose the first variable as the main one. Among relations of the
least possible positive degree in it, a prime relation divides every
other one of that degree.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {K : Type} [Field K] {m : ℕ}

private theorem cancel_top {R : Type} [CommRing R] {p q : R[X]}
    (h : p.natDegree = q.natDegree) (hp : 0 < p.natDegree) :
    (Polynomial.C q.leadingCoeff * p - Polynomial.C p.leadingCoeff * q).natDegree <
      p.natDegree := by
  apply lt_of_le_of_lt (b := p.natDegree - 1) _ (by omega)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  rcases eq_or_lt_of_le (show p.natDegree ≤ k by omega) with he|hl
  · rw [← he, Polynomial.coeff_natDegree, h, Polynomial.coeff_natDegree, mul_comm, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl,
      Polynomial.coeff_eq_zero_of_natDegree_lt (h ▸ hl : q.natDegree < k)]
    simp

private theorem leading_reduction (P Q : Form (Fin (m+1)) K)
    (hp : 0 < P.degreeOf 0) (h : P.degreeOf 0 = Q.degreeOf 0) :
    ∃ U V : Form (Fin (m+1)) K, V ≠ 0 ∧ V.degreeOf 0 = 0 ∧
      (U * P - V * Q).degreeOf 0 < P.degreeOf 0 := by
  let e := finSuccEquiv K[X] m
  have he (f : Form (Fin (m+1)) K) : (e f).natDegree = f.degreeOf 0 :=
    natDegree_finSuccEquiv _
  refine ⟨e.symm (Polynomial.C (e Q).leadingCoeff),
    e.symm (Polynomial.C (e P).leadingCoeff), ?_,?_,?_⟩
  · have hn : P ≠ 0 := ne_zero_of_degreeOf_ne_zero hp.ne'
    simp [hn]
  · rw [← he,e.apply_symm_apply, Polynomial.natDegree_C]
  · rw [← he, map_sub, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply,← he P]
    exact cancel_top (by rw [he,he,h]) (by rwa [he])

theorem divides_at_minimum {P Q : Form (Fin (m+1)) K} {y : Fin (m+1) → K⟦X⟧}
    (hp : Prime P) (hP : read y P = 0) (hQ : read y Q = 0)
    (hpos : 0 < P.degreeOf 0) (h : P.degreeOf 0 = Q.degreeOf 0)
    (hmin : ∀ F, F ≠ 0 → read y F = 0 → P.degreeOf 0 ≤ F.degreeOf 0) :
    P ∣ Q := by
  obtain ⟨U,V,hv,hv₀,he⟩ := leading_reduction P Q hpos h
  have hz : U*P - V*Q = 0 := by
    by_contra hn
    exact he.not_ge (hmin _ hn (by simp [hP,hQ]))
  have hdiv : P ∣ V*Q := by rw [← sub_eq_zero.mp hz]; exact dvd_mul_left _ _
  rcases hp.dvd_or_dvd hdiv with hbad|hh
  · have h' := (inBox_self V).of_dvd hv hbad 0
    exact (hpos.not_ge (h'.trans hv₀.le)).elim
  · exact hh

theorem skip_zero (P : Form (Fin (m+1)) K) (h : P.degreeOf 0 = 0) :
    ∃ Q : Form (Fin m) K, rename Fin.succ Q = P := by
  have he (Q : Form (Fin m) K) :
      finSuccEquiv K[X] m (rename Fin.succ Q) = Polynomial.C Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [finSuccEquiv_apply]
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,rename_X,finSuccEquiv_X_succ]
  obtain ⟨Q,hQ⟩ := Polynomial.natDegree_eq_zero.mp ((natDegree_finSuccEquiv P).trans h)
  exact ⟨Q,(finSuccEquiv K[X] m).injective ((he Q).trans hQ)⟩

end TruthMines.GeometricFractions
