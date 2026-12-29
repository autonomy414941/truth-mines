module

public import TruthMines.Results.UniformSquarefree.Stripping
public import TruthMines.Results.SquarefreeBoxes.Split

/-!
# A private gain even at primes dividing the discriminant

Write the value and derivative as UV and UW in lowest terms. A modulus
m loses at most gcd(m,D), where D combines the content and the auxiliary
Bézout identity. All remaining powers divide V with their full exponent.
-/

@[expose] public section

open Polynomial Real SquarefreeBoxes TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
noncomputable section
namespace UniformSquarefree

lemma mult_ord (v : FinPlace ℚ) {U V : ℤ} (h : U*V ≠ 0) :
    ord v.place (U*V : ℤ) = ord v.place U + ord v.place V := by
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h
  simp only [ord,Int.cast_mul,map_mul]
  rw [show v.place.abv = v.abv from rfl,log_mul (v.abv.pos (Int.cast_ne_zero.mpr hu)).ne'
    (v.abv.pos (Int.cast_ne_zero.mpr hv)).ne',neg_add]

lemma detect {q : ℤ[X]} {n g r : ℕ} (hg : 1 < g) (hr : 0 < r)
    {U V W : ℤ} (ha : q.eval (n : ℤ) ≠ 0)
    (hu : q.eval (n : ℤ) = U*V) (hw : (derivative q).eval (n : ℤ) = U*W)
    (hc : IsCoprime V W) (hd : (g : ℤ)^(r+1) ∣ V) :
    Detection q 1 (g^r) n := by
  have huv := hu ▸ ha
  have hv := (mul_ne_zero_iff.mp (show U*V ≠ 0 from huv)).2
  have hgr : 1 < g^r := one_lt_pow₀ hg hr.ne'
  have hcp : IsCoprime (g : ℤ) W :=
    hc.of_isCoprime_of_dvd_left ((dvd_pow_self _ (Nat.succ_ne_zero r)).trans hd)
  have hn : W ≠ 0 := by
    intro he
    rw [he,Int.isCoprime_iff_gcd_eq_one,Int.gcd_zero_right,Int.natAbs_natCast] at hcp
    exact hg.ne hcp.symm
  have huw := mul_ne_zero (mul_ne_zero_iff.mp huv).1 hn
  refine ⟨hgr,Nat.coprime_one_left _,ha,by rw [hw]; exact huw,?_⟩
  intro v hvp
  have hg' : v.abv g ≠ 1 := by
    intro he
    apply hvp
    rw [Nat.cast_pow,map_pow,he,one_pow]
  have hw' : ord v.place W = 0 := by
    unfold ord
    rw [show v.place.abv = v.abv from rfl, unit_coprime v hcp hg', log_one,neg_zero]
  rw [hu,hw,mult_ord v huv,mult_ord v huw,hw',add_zero,add_sub_cancel_left]
  refine (add_le_add le_rfl (step_le_ord v (Nat.zero_lt_of_lt hg) hg')).trans
    (le_trans ?_ (ord_dvd v hv hd))
  simp only [ord,Int.cast_pow,Int.cast_natCast,Nat.cast_pow,map_pow,log_pow]
  push_cast
  exact le_of_eq (by ring)

lemma detection {f q : ℤ[X]} {D : ℤ} (hD : Resultant q D) (hq : rat f ∣ rat q)
    {n m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hg : 1 < residual m (f.content * D).natAbs)
    (hne : q.eval (n : ℤ) ≠ 0)
    (hd : (m : ℤ)^(r+1) ∣ f.eval (n : ℤ)) :
    Detection q 1 (residual m (f.content * D).natAbs ^ r) n := by
  obtain ⟨U,V,W,hu,hw,hcp⟩ := reduce_pair (B := (derivative q).eval (n : ℤ)) hne
  have huD : U ∣ D := by
    obtain ⟨a,b,he⟩ := hD n
    rw [← he,hu,hw]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right ..) _) (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  have h : (m : ℤ)^(r+1) ∣ f.content * D * V := by
    have hh := hd.trans (absorb_content hq n)
    rw [hu,← mul_assoc] at hh
    exact hh.trans (mul_dvd_mul (mul_dvd_mul_left _ huD) dvd_rfl)
  rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul] at h
  apply detect hg hr hne hu hw hcp
  rw [← Nat.cast_pow,Int.natCast_dvd]
  exact strip hm h

end UniformSquarefree
