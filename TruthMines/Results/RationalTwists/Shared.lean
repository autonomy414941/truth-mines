module

public import TruthMines.Results.RationalTwists.JointCost

/-!
# Common squareclasses

For two representatives of the same twist, the product of the
absolute values of the two forms is a square. We can pay for *both*
supports with its square root, times the two complementary factors.
This gives a strict saving compared with the sum of the heights.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory Vojta.Unbounded.LinearForms

def linked (F : ℤ[X]) (n : ℕ) (p q : Point) :=
  ∃ r : ℕ, r^2 = (form F n p).natAbs * (form F n q).natAbs

lemma linked_of_twist {F : ℤ[X]} {n y v : ℕ} {d : ℤ} {p q : Point}
    (hp : form F n p = d * (y : ℤ)^2) (hq : form F n q = d * (v : ℤ)^2) :
    linked F n p q := by
  refine ⟨d.natAbs*y*v,?_⟩
  simp only [hp,hq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  ring

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

private lemma budget (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1) (h6 : 6 ≤ n) :
    ∃ B : ℝ, ∀ p : Point, regular f p → ∃ g : ℕ,
      Supports (raw f p) (g * (form F n p).natAbs) ∧
      log ((g^2 * (form F n p).natAbs : ℕ) : ℝ) ≤
        B + (2*(f.P.natDegree : ℝ)-2) * log (ht p) := by
  obtain ⟨K,hK,h⟩ := cover_cost f hn hu
  obtain ⟨A,hA,h'⟩ := form_upper F n
  let m := f.P.natDegree
  refine ⟨log (K^2*A),?_⟩
  intro p hp
  obtain ⟨g,hg,hg'⟩ := h p hp
  have hh := ht_one hp.1
  have ht' := zero_lt_one.trans_le hh
  have hg₀ := Nat.pos_of_mul_pos_right hg'.1
  have ha := Nat.pos_of_mul_pos_left hg'.1
  refine ⟨g,hg',?_⟩
  have hl := log_le_log (by positivity : 0 < ((g^2*(form F n p).natAbs : ℕ) : ℝ))
    (show ((g^2*(form F n p).natAbs : ℕ) : ℝ) ≤ (K * ht p^(m+2-n))^2 * (A*ht p^n) by
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hg _) (h' p ht') (abs_nonneg _) (by positivity))
  apply hl.trans
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_mul hK.ne' (by positivity),log_pow,log_mul hA.ne' (by positivity),log_pow,
    log_mul (by positivity) hA.ne',log_pow]
  have hm : n ≤ m + 2 := degree_space f hu
  rw [Nat.cast_sub hm,Nat.cast_add]
  norm_num
  have hi : (6 : ℝ) ≤ n := by exact_mod_cast h6
  unfold m
  linarith only [mul_le_mul_of_nonneg_right hi (log_nonneg hh)]

def duo {α : Type*} (x y : α) (i : Bool) := cond i x y

private lemma joint_support {t u : Signed} {g h a b r : ℕ}
    (hp : Supports t (g*a)) (hq : Supports u (h*b)) (hr : r^2 = a*b) :
    Supports t (g*h*r) ∧ Supports u (g*h*r) := by
  have he : (g*h*r)^2 = g^2*a*(h^2*b) := by rw [mul_pow,hr]; ring
  have hh : 0 < g*h*r := by
    have hg := Nat.pos_of_mul_pos_right hp.1
    have ha := Nat.pos_of_mul_pos_left hp.1
    have hh := Nat.pos_of_mul_pos_right hq.1
    have hb := Nat.pos_of_mul_pos_left hq.1
    have hr' : r ≠ 0 := by intro e; rw [e] at hr; exact (by positivity : 0 < a*b).ne (by simpa using hr)
    have hr₀ := Nat.pos_of_ne_zero hr'
    positivity
  constructor
  · apply hp.enlarge (k := 2) hh
    rw [he]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_pow_self _ (by decide)) dvd_rfl) _
  · apply hq.enlarge (k := 2) hh
    rw [he]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_pow_self _ (by decide)) dvd_rfl) _

theorem joint_saving (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1) (h6 : 6 ≤ n) :
    ∃ B : ℝ, ∀ p q : Point, regular f p → regular f q → linked F n p q →
      Arith.Gauge.mean (jointRad (coverValue f ∘ duo p q)) ≤
        B + ((f.P.natDegree : ℝ)-1) * (log (ht p) + log (ht q)) := by
  obtain ⟨B,h⟩ := budget f hn hu h6
  refine ⟨B,?_⟩
  rintro p q hp hq ⟨r,hr⟩
  obtain ⟨g,hg,h₁⟩ := h p hp
  obtain ⟨k,hk,h₂⟩ := h q hq
  obtain ⟨hs,ht'⟩ := joint_support hg hk hr
  apply (joint_cost f (duo p q) hs.1 (by
    rintro (_|_)
    · exact ⟨hq,ht'⟩
    · exact ⟨hp,hs⟩)).trans
  have he : (g*k*r)^2 = g^2*(form F n p).natAbs*(k^2*(form F n q).natAbs) := by rw [mul_pow,hr]; ring
  have ha := Nat.pos_of_mul_pos_right hg.1
  have hb := Nat.pos_of_mul_pos_left hg.1
  have hc := Nat.pos_of_mul_pos_right hk.1
  have hd := Nat.pos_of_mul_pos_left hk.1
  have he' := congrArg (fun a : ℕ => log (a : ℝ)) he
  change log (((g*k*r)^2 : ℕ) : ℝ) = log ((g^2*(form F n p).natAbs*(k^2*(form F n q).natAbs) : ℕ) : ℝ) at he'
  rw [Nat.cast_pow,log_pow,Nat.cast_mul (g^2*(form F n p).natAbs),
    log_mul (by positivity) (by positivity),Nat.cast_ofNat] at he'
  linarith only [he',h₁,h₂]

end RationalTwists
