module

public import TruthMines.Results.RationalTwists.Local
public import TruthMines.Results.RationalTwists.Repetitions

/-!
# Integrality, local and real conditions on linear images

The integrality of M p together with the common-divisor test modulo v!
is a periodic condition on p. For the other conditions, apply the
matrix directly to the scaled real point.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {m : ℕ} {p q p' : Point} {M : Move}

private lemma term_shift (r : ℚ) {a b : ℤ} (h : a ≡ b [ZMOD ((r.den*m : ℕ) : ℤ)]) :
    ∃ k : ℤ, r*(b:ℚ) = r*(a:ℚ) + (m:ℚ)*k := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨r.num*k,?_⟩
  rw [sub_eq_iff_eq_add'.mp hk]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private def period (R : Row) (m : ℕ) := (R.1.den*m)*(R.2.den*m)

private lemma period_pos (R : Row) (hm : 0 < m) : 0 < period R m :=
  Nat.mul_pos (Nat.mul_pos R.1.den_pos hm) (Nat.mul_pos R.2.den_pos hm)

private lemma row_shift (R : Row) (h : congr (period R m) p p') :
    ∃ k : ℤ, row R p' = row R p + (m:ℚ)*k := by
  obtain ⟨i,hi⟩ := term_shift R.1 (m := m) (h.weaken (dvd_mul_right ..)).1
  obtain ⟨j,hj⟩ := term_shift R.2 (m := m) (h.weaken (dvd_mul_left ..)).2
  refine ⟨i+j,?_⟩
  rw [row,row,hi,hj,Int.cast_add]
  ring

private lemma move_shift (h : congr (period M.1 m * period M.2 m) p p') (he : sends M p q) :
    ∃ q', sends M p' q' ∧ congr m q q' := by
  obtain ⟨i,hi⟩ := row_shift M.1 (h.weaken (dvd_mul_right ..))
  obtain ⟨j,hj⟩ := row_shift M.2 (h.weaken (dvd_mul_left ..))
  refine ⟨(q.1+m*i,q.2+m*j),⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,hi,he.1]
  · simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,hj,he.2]
  · exact Int.modEq_iff_dvd.mpr ⟨i,add_sub_cancel_left ..⟩
  · exact Int.modEq_iff_dvd.mpr ⟨j,add_sub_cancel_left ..⟩

def feasible (M : Move) (v : ℕ) (p : Point) :=
  ∃ q, sends M p q ∧ noCommon v q

lemma stable_feasible (M : Move) (v : ℕ) : Stable (fun _ => feasible M v) := by
  have h (p p' : Point) (he : congr (period M.1 v.factorial * period M.2 v.factorial) p p') :
      feasible M v p → feasible M v p' := by
    rintro ⟨q,hq,hc⟩
    obtain ⟨q',h₁,h₂⟩ := move_shift he hq
    exact ⟨q',h₁,(noCommon_of_congr h₂).mp hc⟩
  have hv := Nat.factorial_pos v
  exact Stable.of_congr (Nat.mul_pos (period_pos M.1 hv) (period_pos M.2 hv))
    (fun _ _ _ _ p q he => ⟨h p q he,h q p ⟨he.1.symm,he.2.symm⟩⟩)

def lin (R : Row) (u : ℝ × ℝ) : ℝ := R.1*u.1 + R.2*u.2

def act (M : Move) (u : ℝ × ℝ) := (lin M.1 u,lin M.2 u)

lemma lin_poly (R : Row) : IsPoly (lin R) :=
  ((IsPoly.const _).mul IsPoly.fst).add ((IsPoly.const _).mul IsPoly.snd)

lemma scaled_act (h : sends M p q) (X : ℝ) :
    act M (scaled X p) = scaled X q := by
  have h₁ := congrArg (fun x : ℚ => (x : ℝ)) h.1
  have h₂ := congrArg (fun x : ℚ => (x : ℝ)) h.2
  simp only [row,Rat.cast_intCast,Rat.cast_add,Rat.cast_mul] at h₁ h₂
  simp only [act,lin,scaled,realPt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,h₁,h₂]
  ext <;> simp <;> ring

def precedes (u w : ℝ × ℝ) := w.1*u.2 < u.1*w.2

lemma scaled_precedes {X : ℝ} (hx : 0 < X) (hp : 0 < p.2) (hq : 0 < q.2) :
    precedes (scaled X p) (scaled X q) ↔ ratio q < ratio p := by
  rw [ratio,ratio,div_lt_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hp)]
  have he : (q.1 : ℝ)*p.2 < (p.1 : ℝ)*q.2 ↔ (q.1 : ℚ)*p.2 < (p.1 : ℚ)*q.2 := by
    norm_cast
  rw [← he]
  simp only [precedes,scaled,realPt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [mul_mul_mul_comm,mul_mul_mul_comm X⁻¹ (p.1 : ℝ)]
  exact mul_lt_mul_iff_right₀ (by positivity)

lemma stable_precedes (M : Move) :
    Stable (fun X p => precedes (scaled X p) (act M (scaled X p))) :=
  ((lin_poly M.1).mul IsPoly.snd).lt (IsPoly.fst.mul (lin_poly M.2))

end RationalTwists
