module

public import TruthMines.Core.NumberTheory.PowerFree.BinaryForms
public import TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors

/-!
# Pulling a binary form back from an abc triple

Homogenizing the marked cover produces a primitive triple after
division by a bounded integer. The primes in the denominator of the
rational argument are accounted for by the fibre at infinity.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.AbcCounting

private lemma form_dvd {P Q : ℤ[X]} {p : Point} (hp : p.2 ≠ 0) (h : P ∣ Q) (hq : Q ≠ 0) :
    form P P.natDegree p ∣ form Q Q.natDegree p := by
  obtain ⟨G,rfl⟩ := h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hq
  rw [natDegree_mul h₁ h₂,form_mul le_rfl le_rfl hp]
  exact dvd_mul_right ..

lemma form_content (P : ℤ[X]) {p : Point} (hp : prim p) :
    Nat.gcd (form P P.natDegree p).natAbs p.2.natAbs ∣ P.leadingCoeff.natAbs := by
  let g := Nat.gcd (form P P.natDegree p).natAbs p.2.natAbs
  have hb : (p.2 : ZMod g) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..))
  have ha : (form P P.natDegree p : ZMod g) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..))
  rw [cast_form,hb,bin_zero,coeff_natDegree,← Int.cast_pow,← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow] at ha
  have hc : g.Coprime (p.1.natAbs^P.natDegree) :=
    (hp.2.symm.pow_right _).of_dvd_left (Nat.gcd_dvd_right ..)
  exact hc.dvd_of_dvd_mul_right ha

variable {F : ℤ[X]} (f : Pullback F) {p : Point}

def marked (p : Point) := form f.T f.T.natDegree p

def first (p : Point) := form f.P f.P.natDegree p

def last (p : Point) := f.D * p.2^f.P.natDegree

def raw (p : Point) : Signed := (first f p,last f p-first f p,-last f p)

def triple (p : Point) := reduce (common (raw f p)) (raw f p)

lemma last_ne (hp : prim p) : last f p ≠ 0 :=
  mul_ne_zero f.d_ne (pow_ne_zero _ hp.1.ne')

lemma marked_degree : f.T ≠ 0 := ne_zero_of_natDegree_gt (show 0 < f.T.natDegree by rw [f.degree]; omega)

lemma pullback_dvd (hp : prim p) :
    first f p * (last f p - first f p) ∣ f.B * (marked f p)^f.w := by
  have h₁ := ne_zero_of_natDegree_gt f.positive
  have h₂ : f.P - C f.D ≠ 0 := ne_zero_of_natDegree_gt (by rw [natDegree_sub_C]; exact f.positive)
  have h₃ : (f.P-C f.D).natDegree ≤ f.P.natDegree := by rw [natDegree_sub_C]
  have he : form (f.P-C f.D) f.P.natDegree p = first f p - last f p := by
    apply Int.cast_injective (α := ℚ)
    rw [form_eval h₃ hp.1.ne',Int.cast_sub,first,form_eval le_rfl hp.1.ne',
      ratPoly,Polynomial.map_sub,map_C,eval_sub,eval_C,last,Int.cast_mul,Int.cast_pow,eq_intCast]
    unfold ratPoly
    ring
  have hn := C_ne_zero.mpr f.b_ne
  have hv := form_dvd hp.1.ne' f.support (mul_ne_zero hn (pow_ne_zero f.w (marked_degree f)))
  rw [natDegree_mul h₁ h₂,natDegree_sub_C,form_mul le_rfl h₃ hp.1.ne',
    he,natDegree_mul hn (pow_ne_zero _ (marked_degree f)),natDegree_C,zero_add,natDegree_pow] at hv
  have hh : form (C f.B*f.T^f.w) (f.w*f.T.natDegree) p = f.B * (marked f p)^f.w := by
    apply Int.cast_injective (α := ℚ)
    have hd : (C f.B*f.T^f.w).natDegree ≤ f.w*f.T.natDegree := by
      rw [natDegree_mul hn (pow_ne_zero _ (marked_degree f)),natDegree_C,zero_add,natDegree_pow]
    rw [form_eval hd hp.1.ne',ratPoly,Polynomial.map_mul,map_C,Polynomial.map_pow,
      eval_mul,eval_C,eval_pow,eq_intCast,Int.cast_mul,Int.cast_pow,marked,form_eval le_rfl hp.1.ne',
      Nat.mul_comm f.w,pow_mul,mul_pow]
    unfold ratPoly
    ring
  rw [hh,← neg_sub (last f p),mul_neg,neg_dvd] at hv
  exact hv

lemma raw_solution (hp : prim p) (h : marked f p ≠ 0) : Solution (raw f p) := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (ne_zero_of_dvd_ne_zero
    (mul_ne_zero f.b_ne (pow_ne_zero f.w h)) (pullback_dvd f hp))
  exact ⟨by simp [raw],ha,hb,neg_ne_zero.mpr (last_ne f hp)⟩

def content := f.D.natAbs * f.P.leadingCoeff.natAbs ^ f.P.natDegree

theorem content_pos : 0 < content f :=
  Nat.mul_pos (Int.natAbs_pos.mpr f.d_ne) (pow_pos (Int.natAbs_pos.mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt f.positive))) _)

theorem common_dvd (hp : prim p) (h : marked f p ≠ 0) :
    common (raw f p) ∣ content f := by
  let g := common (raw f p)
  have hv : (g : ℤ) * (triple f p).2.2 = -last f p :=
    congrArg (fun u : Signed => u.2.2) (recover (raw_solution f hp h))
  have hd : g ∣ (last f p).natAbs := Int.natCast_dvd.mp (dvd_neg.mp ⟨_,hv.symm⟩)
  rw [last,Int.natAbs_mul,Int.natAbs_pow] at hd
  have hh := Nat.dvd_gcd (show g ∣ (first f p).natAbs from Nat.gcd_dvd_left ..) hd
  exact hh.trans ((gcd_mul_dvd_mul_gcd ..).trans (mul_dvd_mul (Nat.gcd_dvd_right ..)
    (gcd_pow_right_dvd_pow_gcd.trans (pow_dvd_pow_of_dvd (form_content f.P hp) _))))

end RationalTwists
