module

public import TruthMines.Results.RationalTwists.MoveTests

/-!
# The test for an earlier rational representation

With the two extraction factors prescribed, comparison of the signed
labels becomes a homogeneous polynomial equation. The ordering is by
the rational parameter. Both tests are unchanged by positive dilation.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {n y v : ℕ} {p q : Point} {M : Move} {X L : ℝ}

def earlier (n y v : ℕ) (L : ℝ) (M : Move) (X : ℝ) (p : Point) :=
  ∃ q, sends M p q ∧ noCommon v q ∧ 0 < q.2 ∧ marked f q ≠ 0 ∧ ht q ≤ L*X ∧
    q.1*p.2 < p.1*q.2 ∧ form F n p * (v : ℤ)^2 = form F n q * (y : ℤ)^2

lemma scaled_pos (hx : 0 < X) (p : Point) : 0 < (scaled X p).2 ↔ 0 < p.2 := by
  simp only [scaled,realPt,Prod.smul_snd,smul_eq_mul,
    mul_pos_iff_of_pos_left (inv_pos.mpr hx),Int.cast_pos]

lemma scaled_ne (hx : 0 < X) (q : Point) :
    poly f.T f.T.natDegree (scaled X q) ≠ 0 ↔ marked f q ≠ 0 := by
  rw [scaled_poly,mul_ne_zero_iff,Int.cast_ne_zero,and_iff_right (by positivity)]
  rfl

private lemma scaled_equal (F : ℤ[X]) (n y v : ℕ) (p q : Point) (hx : 0 < X) :
    poly F n (scaled X p) * (v : ℝ)^2 = poly F n (scaled X q) * (y : ℝ)^2 ↔
    form F n p * (v : ℤ)^2 = form F n q * (y : ℤ)^2 := by
  rw [scaled_poly,scaled_poly,mul_assoc,mul_assoc,
    mul_right_inj' (show X⁻¹^n ≠ 0 by positivity)]
  norm_cast

private lemma order_scale (hx : 0 < X) (p q : Point) :
    precedes (scaled X p) (scaled X q) ↔ q.1*p.2 < p.1*q.2 := by
  simp only [precedes,scaled,realPt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [mul_mul_mul_comm,mul_mul_mul_comm X⁻¹ (p.1 : ℝ),
    mul_lt_mul_iff_right₀ (by positivity : 0 < X⁻¹*X⁻¹)]
  norm_cast

lemma stable_earlier (n y v : ℕ) (L : ℝ) (M : Move) : Stable (earlier f n y v L M) := by
  have a := lin_poly M.1
  have b := lin_poly M.2
  have h₁ := (IsPoly.fst.bin IsPoly.snd F n).mul (IsPoly.const ((v:ℝ)^2))
  have h₂ := (a.bin b F n).mul (IsPoly.const ((y:ℝ)^2))
  have h := (stable_feasible M v).and (b.positive.and ((a.bin b f.T f.T.natDegree).nonzero.and
    (((a.bounded L).and (b.bounded L)).and ((stable_precedes M).and (h₁.eq h₂)))))
  refine h.equiv ?_
  intro X hx p
  let R (w : ℝ × ℝ) := 0 < w.2 ∧ poly f.T f.T.natDegree w ≠ 0 ∧
    (|w.1| ≤ L ∧ |w.2| ≤ L) ∧ precedes (scaled X p) w ∧
    poly F n (scaled X p) * (v:ℝ)^2 = poly F n w * (y:ℝ)^2
  change feasible M v p ∧ R (act M (scaled X p)) ↔ _
  have he (q : Point) (hq : sends M p q) :
      R (act M (scaled X p)) ↔ 0 < q.2 ∧ marked f q ≠ 0 ∧ ht q ≤ L*X ∧
        q.1*p.2 < p.1*q.2 ∧ form F n p * (v : ℤ)^2 = form F n q * (y : ℤ)^2 := by
    rw [scaled_act hq]
    unfold R
    rw [scaled_pos hx,scaled_ne f hx,scaled_height hx,order_scale hx,scaled_equal _ _ _ _ _ _ hx]
  constructor
  · rintro ⟨⟨q,hq,hc⟩,hr⟩
    exact ⟨q,hq,hc,(he q hq).mp hr⟩
  rintro ⟨q,hq,hc,hr⟩
  exact ⟨⟨q,hq,hc⟩,(he q hq).mpr hr⟩

lemma earlier_iff (hn : 2 ≤ n) (hy : 0 < y) (hv : 0 < v) (hp : prim p)
    {d : ℤ} (hd : Free 2 d.natAbs) (he : form F n p = d*(y:ℤ)^2) :
    earlier f n y v L M X p ↔ ∃ q, sends M p q ∧ regular f q ∧ ht q ≤ L*X ∧
      ratio q < ratio p ∧ form F n q = d*(v:ℤ)^2 := by
  have ho (q : Point) (hq : 0 < q.2) : q.1*p.2 < p.1*q.2 ↔ ratio q < ratio p :=
    (order_scale one_pos p q).symm.trans (scaled_precedes one_pos hp.1 hq)
  constructor
  · rintro ⟨q,hq,hc,hb,hm,ht',ho',he'⟩
    have h₀ : form F n q = d*(v:ℤ)^2 := by
      apply mul_right_cancel₀ (by positivity : (y : ℤ)^2 ≠ 0)
      rw [← he',he]
      ring
    have h₁ := (exact_signed hv).mpr ⟨d,hd,h₀⟩
    exact ⟨q,hq,⟨(prim_local hn hv hb h₁).mpr hc,hm⟩,ht',(ho q hb).mp ho',h₀⟩
  rintro ⟨q,hq,hr,ht',ho',he'⟩
  exact ⟨q,hq,prim_noCommon hr.1 _,hr.1.1,hr.2,ht',(ho q hr.1.1).mpr ho',
    by rw [he,he']; ring⟩

def skipped (n y T : ℕ) (L : ℝ) (S : Finset Move) (X : ℝ) (p : Point) :=
  ∃ v ∈ factors T, ∃ M ∈ S, earlier f n y v L M X p

lemma stable_skipped (n y T : ℕ) (L : ℝ) (S : Finset Move) : Stable (skipped f n y T L S) :=
  Stable.any (fun v _ => Stable.any (fun M _ => stable_earlier f n y v L M))

end RationalTwists
