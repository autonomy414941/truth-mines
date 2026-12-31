module

public import TruthMines.Results.RationalTwists.Peak

/-!
# Support of the triple

Outside the binary form itself, the prime support costs a factor of
order H^(m+2-n), where m is the degree of the cover. At odd polynomial
degree one power of the denominator is already in the binary form.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory UniqueFactorizationMonoid

def entries (t : Signed) := t.1.natAbs * t.2.1.natAbs * t.2.2.natAbs

def Supports (t : Signed) (a : ℕ) := 0 < a ∧ ∃ k : ℕ, entries t ∣ a^k

lemma Supports.enlarge {t : Signed} {a b k : ℕ} (h : Supports t a)
    (hb : 0 < b) (hd : a ∣ b^k) : Supports t b := by
  obtain ⟨_,m,hm⟩ := h
  exact ⟨hb,k*m,by rw [pow_mul]; exact hm.trans (pow_dvd_pow_of_dvd hd _)⟩

lemma Supports.rad_le {t : Signed} {a : ℕ} (h : Supports t a) :
    productRad t ≤ a := by
  obtain ⟨ha,m,hm⟩ := h
  rw [productRad,ABC.radical_eq]
  exact Nat.le_of_dvd ha ((radical_dvd_radical hm (pow_ne_zero _ ha.ne')).trans
    (radical_pow_dvd.trans radical_dvd_self))

variable {F : ℤ[X]} (f : Pullback F) {p : Point}

private lemma raw_support (hp : regular f p) : Supports (raw f p)
    (f.D.natAbs * f.B.natAbs * (p.2 * marked f p).natAbs) := by
  have ht := Int.natAbs_dvd_natAbs.mpr (pullback_dvd f hp.1)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at ht
  have hD := Int.natAbs_pos.mpr f.d_ne
  have hB := Int.natAbs_pos.mpr f.b_ne
  have hb := Int.natAbs_pos.mpr hp.1.1.ne'
  have hu := Int.natAbs_pos.mpr hp.2
  rw [Int.natAbs_mul]
  let k := 1 + f.P.natDegree + f.w
  refine ⟨by positivity,k,?_⟩
  have hk : 1 ≤ k := by unfold k; omega
  simp only [entries,raw,Int.natAbs_neg,last,Int.natAbs_mul,Int.natAbs_pow] at ht ⊢
  rw [mul_pow,mul_pow,mul_pow]
  apply (mul_dvd_mul ht (dvd_refl _)).trans
  rw [show (f.B.natAbs * (marked f p).natAbs^f.w) *
      (f.D.natAbs * p.2.natAbs^f.P.natDegree) =
      (f.D.natAbs*f.B.natAbs) * (p.2.natAbs^f.P.natDegree * (marked f p).natAbs^f.w) by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ (Nat.ne_of_gt hk)) (dvd_pow_self _ (Nat.ne_of_gt hk)))
    (mul_dvd_mul (pow_dvd_pow _ (by unfold k; omega)) (pow_dvd_pow _ (by unfold k; omega)))

lemma reduced_support {a : ℕ} (hp : regular f p) (h : Supports (raw f p) a) :
    Supports (triple f p) a := by
  obtain ⟨ha,m,hm⟩ := h
  refine ⟨ha,m,dvd_trans ?_ hm⟩
  have he : dilate (common (raw f p)) (triple f p) = raw f p :=
    recover (raw_solution f hp.1 hp.2)
  conv_rhs => rw [← he]
  simp only [entries,dilate,Int.natAbs_mul]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_left ..) (dvd_mul_left ..)) (dvd_mul_left ..)

variable {n : ℕ}

lemma degree_space (hd : n ≤ F.natDegree+1) : n ≤ f.P.natDegree + 2 := by
  have hh := natDegree_le_of_dvd f.marked (marked_degree f)
  rw [f.degree] at hh
  omega

private lemma complementary (hn : F.natDegree ≤ n) (hd : n ≤ F.natDegree+1) :
    ∃ G : ℤ[X], ∀ p : Point, prim p →
      p.2 * marked f p = form F n p * form G (f.P.natDegree+2-n) p := by
  obtain ⟨G,hG⟩ := f.marked
  have hv := marked_degree f
  rw [hG] at hv
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hv
  have he := f.degree
  rw [hG,natDegree_mul h₁ h₂] at he
  have hg : G.natDegree ≤ f.P.natDegree + 2 - n := by omega
  refine ⟨G,?_⟩
  intro p hp
  rw [← form_mul hn hg hp.1.ne',Nat.add_sub_of_le (degree_space f hd),← hG,
    show f.P.natDegree + 2 = f.T.natDegree+1 by rw [f.degree],
    form_raise le_rfl _ hp.1.ne',pow_one,mul_comm]
  rfl

theorem cover_cost (hn : F.natDegree ≤ n) (hd : n ≤ F.natDegree+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, regular f p →
      ∃ g : ℕ, (g : ℝ) ≤ C * ht p^(f.P.natDegree+2-n) ∧
        Supports (raw f p) (g * (form F n p).natAbs) := by
  obtain ⟨G,hg⟩ := complementary f hn hd
  obtain ⟨A,hA,h⟩ := form_upper G (f.P.natDegree+2-n)
  have hD := Int.natAbs_pos.mpr f.d_ne
  have hB := Int.natAbs_pos.mpr f.b_ne
  refine ⟨((f.D.natAbs * f.B.natAbs : ℕ) : ℝ) * A,by positivity,?_⟩
  intro p hp
  refine ⟨f.D.natAbs * f.B.natAbs * (form G (f.P.natDegree+2-n) p).natAbs,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h p (zero_lt_one.trans_le (ht_one hp.1))) (by positivity)
  have hs := raw_support f hp
  rw [hg p hp.1,Int.natAbs_mul,mul_comm (form F n p).natAbs,← mul_assoc] at hs
  exact hs

end RationalTwists
