import TruthMines.RationalTwists.Labels

/-!
# Rational points and integral binary-form values

For even homogeneous degree n a rational solution at a/b gives an
integer square factor after multiplying the second coordinate by
b^(n/2). Squarefreeness of the signed label forces integrality.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open IntegralTwists (box mem_box)

/-- Signed squarefree twists with a nontrivial affine rational point.
There is no bound on either rational coordinate or its denominator. -/
def twists (F : ℤ[X]) (D : ℝ) : Finset ℤ :=
  (box D).filter (fun d => Squarefree d ∧ ∃ x y : ℚ, y ≠ 0 ∧
    (d:ℚ)*y^2 = (F.map (algebraMap ℤ ℚ)).eval x)

variable {F : ℤ[X]} {n : ℕ} {a d : ℤ} {D X L : ℝ}

lemma mem_twists : d ∈ twists F D ↔ |(d:ℝ)| ≤ D ∧ Free 2 d.natAbs ∧
    ∃ x y : ℚ, y ≠ 0 ∧ (d:ℚ)*y^2 = (ratPoly F).eval x := by
  rw [twists,mem_filter,mem_box,free_two,Int.squarefree_natAbs,ratPoly,
    RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ)]

private lemma square_integral (hd : Free 2 d.natAbs) {r : ℚ} (hr : r ≠ 0)
    (he : (a:ℚ) = (d:ℚ)*r^2) : ∃ y : ℕ, 0 < y ∧ a = d*(y:ℤ)^2 := by
  have hn := r.den_pos
  have hh : a * (r.den : ℤ)^2 = d * r.num^2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [he,mul_assoc,← mul_pow,Rat.mul_den_eq_num]
  have hdiv : r.den^2 ∣ d.natAbs := by
    have h := congrArg Int.natAbs hh
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
    apply (r.reduced.symm.pow 2 2).dvd_of_dvd_mul_right
    rw [← h]
    exact dvd_mul_left ..
  have h₁ : r.den = 1 := Nat.isUnit_iff.mp ((free_two _).mp hd r.den (by simpa [sq] using hdiv))
  refine ⟨r.num.natAbs,Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr),?_⟩
  rw [Int.natAbs_sq]
  simpa [h₁] using hh

theorem correspondence (hn : F.natDegree ≤ n) (he : Even n) (hd : Free 2 d.natAbs) :
    (∃ x y : ℚ, y ≠ 0 ∧ (d:ℚ)*y^2 = (ratPoly F).eval x) ↔
      ∃ (p : Point) (v : ℕ), prim p ∧ 0 < v ∧ form F n p = d*(v:ℤ)^2 := by
  obtain ⟨m,rfl⟩ := he
  constructor
  · rintro ⟨x,y,hy,h⟩
    let p := reprPt x
    have hp : prim p := prim_repr _
    have hb : (0:ℚ) < p.2 := by exact_mod_cast hp.1
    have hz : (form F (m+m) p : ℚ) = (d:ℚ)*((p.2:ℚ)^m*y)^2 := by
      rw [form_eval hn hp.1.ne',show ratio p = x from ratio_repr _,← h,pow_add]
      ring
    obtain ⟨v,hv,hv'⟩ := square_integral hd (mul_ne_zero (pow_ne_zero _ hb.ne') hy) hz
    exact ⟨p,v,hp,hv,hv'⟩
  rintro ⟨p,v,hp,hv,h⟩
  have hb : (0:ℚ) < p.2 := by exact_mod_cast hp.1
  refine ⟨ratio p,(v:ℚ)/(p.2:ℚ)^m,by positivity,?_⟩
  have hz := form_eval hn hp.1.ne'
  rw [h,Int.cast_mul,Int.cast_pow,Int.cast_natCast,pow_add] at hz
  rw [div_pow,← mul_div_assoc,div_eq_iff (by positivity),hz]
  ring

lemma represented (hn : F.natDegree ≤ n) (he : Even n) : d ∈ twists F D ↔
    Free 2 d.natAbs ∧ |(d:ℝ)| ≤ D ∧
      ∃ (p : Point) (v : ℕ), prim p ∧ 0 < v ∧ form F n p = d*(v:ℤ)^2 := by
  rw [mem_twists]
  exact ⟨fun h => ⟨h.2.1,h.1,(correspondence hn he h.2.1).mp h.2.2⟩,
    fun h => ⟨h.2.1,h.1,(correspondence hn he h.1).mpr h.2.2⟩⟩

lemma truncated_subset (hn : F.natDegree ≤ n) (he : Even n) {f : Pullback F} {T : ℕ} :
    truncated f n T L X ⊆ twists F (X^n) := by
  intro d hd
  obtain ⟨hf,hb,p,hr,_,y,hy,h⟩ := mem_truncated.mp hd
  exact (represented hn he).mpr ⟨hf,hb,p,y,hr.1,factor_pos hy,h⟩

end RationalTwists
