module

public import TruthMines.Results.JacobianDegreeColumn.Axis


/-!
# Entering the descent from the two total degrees
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {m n g : ℕ} {P Q : MvPolynomial (Fin 2) K}

private theorem total_exponent (p : Fin 2 →₀ ℕ) :
    (p.sum fun _ e => e) = p 0+p 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]

private theorem total_face (hg : 0 < g) (hm : 0 < m) (hp : P.totalDegree = g*m) :
    Bound 1 1 (m*(g : ℤ)) (ofPoly P) ∧ face 1 1 (m*(g : ℤ)) (ofPoly P) ≠ 0 := by
  constructor
  · rintro ⟨i,j⟩ hj
    have hi : 0 ≤ i := isPolynomialSupport_ofPoly P _ hj
    lift i to ℕ using hi
    rw [Finsupp.mem_support_iff,coeff_ofPoly_nat,coeffXY] at hj
    have hw := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hj)
    rw [hp,total_exponent,xyExp_zero,xyExp_one,mul_comm g m] at hw
    simp only [weight,one_mul]
    exact_mod_cast hw
  have hn : P.support.Nonempty := by
    by_contra he
    have hz : P.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree,Finset.not_nonempty_iff_eq_empty.mp he,Finset.sup_empty]
      rfl
    exact (Nat.mul_pos hg hm).ne' (hp.symm.trans hz)
  obtain ⟨p,hp',hw⟩ := Finset.exists_mem_eq_sup P.support hn (fun p => p.sum fun _ e => e)
  change P.totalDegree = _ at hw
  rw [hp,total_exponent,mul_comm g m] at hw
  have hv : Tip (p 0) (p 1) (ofPoly P) := by
    rw [Tip,coeff_of_point]
    exact MvPolynomial.mem_support_iff.mp hp'
  apply hv.face_ne (by decide)
  rw [one_mul,one_mul]
  exact_mod_cast hw.symm

/-- The reductions through positive slopes preserve an upper bound by g.
No minimality or choice of a pair of lower total degrees is involved. -/
theorem input_start [CharZero K] [IsAlgClosed K] (hg : 0 < g) (hi : Reduced m n)
    (hp : P.totalDegree = g*m) (hq : Q.totalDegree = g*n) (hj : IsPlanarKellerPair P Q) :
    Start K g m n := by
  obtain ⟨c,hj⟩ := hj
  have hm := hi.lower
  have hn := hi.second
  by_contra avoid
  have h : Ordinary m n (ofPoly P) (ofPoly Q) := by
    refine ⟨⟨hi,c,c.ne_zero,?_⟩,isPolynomialSupport_ofPoly _,isPolynomialSupport_ofPoly _⟩
    rw [← ofPoly_jacobianBracket,hj,ofPoly_C]
  obtain ⟨bp,fp⟩ := total_face hg (by omega : 0 < m) hp
  obtain ⟨bq,fq⟩ := total_face hg (by omega : 0 < n) hq
  have gap : (1 : ℤ)+1 < (m+(n : ℤ))*g := by
    have h₁ : (1 : ℤ) ≤ g := by omega
    have h₂ : (3 : ℤ) ≤ m+n := by omega
    nlinarith
  obtain ⟨B,w⟩ := h.pair.chart (by decide : (0 : ℤ) < 1) (Int.gcd_one_left 1)
    (by decide) (by exact_mod_cast hg) bp bq fp fq gap
  obtain ⟨k,U,V,_,ha⟩ := h.positive_axis w avoid (by decide) le_rfl (fun _ => rfl)
  exact no_axis ha (slope_cap ha.vertex.hr 1)

theorem exclude_closed [CharZero K] [IsAlgClosed K] (hg : 0 < g) (hu : g ≤ 34)
    (hm : 2 ≤ m) (he : Even m) (hn : n+1 = 3*m)
    (hp : P.totalDegree = g*m) (hq : Q.totalDegree = g*n) :
    ¬ IsPlanarKellerPair P Q := by
  intro hj
  have hc : m.Coprime n := by
    have ha : m.gcd n ∣ n+1 := by
      rw [hn]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left m n) _
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_right m n)).mp ha)
  obtain ⟨j,b,r,s,U,V,hj',hb,hb',hs,h,v⟩ :=
    input_start hg ⟨hm,by omega,hc⟩ hp hq hj
  have mk : marked j b = true := initial_mark hj' hb (by omega)
  exact descend he hn mk (fun _ _ => ⟨h.hp,h.hq,.inl hs⟩) v (slope_cap v.hr s)

end
end TruthMines.JacobianDegreeColumn
