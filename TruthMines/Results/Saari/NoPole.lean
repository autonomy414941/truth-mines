module

public import TruthMines.Results.Saari.Peak
public import TruthMines.Results.Saari.Jet

/-!
# The sixth-power obstruction

An inverse length of maximal value M > 1 would give squared transverse
force of value M⁶. The phase constraint bounds each measured velocity
in the corresponding local scale. Hence the kinetic part of the second
potential derivative has value at most M⁵.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Results.Saari.Frame

variable {E : Type*} [Fintype E] {D : Frame E} {x u a : Plane}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {M : Γ} {i j : E}

namespace Peak

variable (p : D.Peak x v M i j)
include p

lemma velocity (ht : v (sq (det x u)) ≤ 1)
    (hph : det x u * conj (D.shear x) + conj (det x u) * D.shear x = 0) :
    v (det x u) ≤ v (ev (D.l i) x) ^ 2 := by
  have he : v (det x u) * v (conj (D.shear x)) =
      v (conj (det x u)) * v (D.shear x) := by
    rw [← map_mul,eq_neg_of_add_eq_zero_left hph,Valuation.map_neg,map_mul]
  have hp := one_pos.trans p.large
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le
  apply le_of_mul_le_mul_left (a := M^6) _ (pow_pos hp _)
  calc
    _ = v (sq (D.shear x)) * v (det x u)^2 := by rw [p.shear_sq]
    _ = v (det x u) * v (D.shear x) * (v (det x u) * v (conj (D.shear x))) := by
      rw [sq,map_mul,pow_two]; ac_rfl
    _ = v (sq (det x u)) * v (D.shear x)^2 := by
      rw [he,sq,map_mul,pow_two]; ac_rfl
    _ ≤ v (D.shear x)^2 := mul_le_of_le_one_left zero_le ht
    _ = _ := by rw [p.shear_size,mul_pow,← pow_mul]

lemma measured (hb : v (ip x u) ≤ 1) (ht : v (sq (det x u)) ≤ 1)
    (hph : det x u * conj (D.shear x) + conj (det x u) * D.shear x = 0) (k : E) :
    v (ev (D.l k) u) ≤ v (ev (D.l i) x) := by
  rw [← one_mul (v _),← p.inertia,← map_mul,ev_decomp]
  apply v.map_add_le
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hb).trans (p.eval k)
  have hc := p.swap.off k
  rw [opp_opp] at hc
  rw [map_mul]
  apply le_trans (mul_le_mul (p.velocity ht hph) hc zero_le zero_le)
  rw [pow_two,mul_assoc,p.unit,mul_one]

lemma kinetic (hb : v (ip x u) ≤ 1) (hc : v (ip u x) ≤ 1)
    (ht : v (sq (det x u)) ≤ 1)
    (hph : det x u * conj (D.shear x) + conj (det x u) * D.shear x = 0)
    (k : E) : v (sq (ev (D.l k) u)) ≤ 1 ∧
      v (flow (ev (D.l k) x) (ev (D.l k) u)) ≤ 1 := by
  have h₁ := p.measured hb ht hph k
  have h₂ := p.swap.measured (u := u) (by rw [opp_apply,ip_conj]; exact hc)
    (by rw [opp_apply,sq_conj]; exact ht) hph k
  rw [sq,map_mul,flow]
  constructor
  · exact (mul_le_mul h₁ h₂ zero_le zero_le).trans_eq p.unit
  apply v.map_add_le
  · rw [map_mul]
    exact (mul_le_mul h₁ (p.swap.eval k) zero_le zero_le).trans_eq p.unit
  rw [map_mul]
  exact (mul_le_mul (p.eval k) h₂ zero_le zero_le).trans_eq p.unit

lemma bend_le (hb : v (ip x u) ≤ 1) (hc : v (ip u x) ≤ 1)
    (ht : v (sq (det x u)) ≤ 1)
    (hph : det x u * conj (D.shear x) + conj (det x u) * D.shear x = 0)
    (h34 : v (3/4) ≤ 1) : v (D.bend x u) ≤ M^5 := by
  apply v.map_sum_le
  intro k _
  obtain ⟨hs,hf⟩ := p.kinetic hb hc ht hph k
  rw [map_mul,p.good.weight,one_mul]
  apply v.map_sub_le
  · rw [map_mul,map_mul,map_pow,map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hf)).trans
      ((mul_le_of_le_one_left zero_le h34).trans (pow_le_pow_left₀ zero_le (p.top k) _))
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_right zero_le hs).trans
    ((pow_le_pow_left₀ zero_le (p.top k) _).trans
      (pow_le_pow_right₀ p.large.le (by decide)))

lemma absurd (hl : D.law x a)
    (htan : ip x u + ip u x = 0) (hfl : D.flux x u = 0)
    (h2 : D.bend x u + ip a a = 0)
    (hb : v (ip x u) ≤ 1) (hc : v (ip u x) ≤ 1)
    (ht : v (sq (det x u)) ≤ 1)
    (hp : v (D.potential x) ≤ 1) (h34 : v (3/4) ≤ 1) : False := by
  have hsmall : v (sq (D.potential x)) < M^6 := by
    rw [sq,potential_conj,map_mul]
    exact ((mul_le_of_le_one_left zero_le hp).trans hp).trans_lt
      (one_lt_pow₀ p.large (by decide))
  have he : v (D.bend x u) = M^6 := by
    rw [eq_neg_of_add_eq_zero_left h2,Valuation.map_neg,← one_mul (v _),← p.inertia,
      ← map_mul,hl.squared p.free,v.map_add_eq_of_lt_right,p.shear_sq]
    rwa [p.shear_sq]
  have hm := p.bend_le hb hc ht (phase hl p.free htan hfl) h34
  rw [he] at hm
  exact (not_le_of_gt (pow_lt_pow_right₀ p.large (by decide : 5 < 6))) hm

end Peak

theorem no_pole (hg : D.Good v) (hx : D.free x) (hl : D.law x a)
    (htan : ip x u + ip u x = 0) (hfl : D.flux x u = 0)
    (h2 : D.bend x u + ip a a = 0)
    (hi : v (ip x x) = 1) (hb : v (ip x u) ≤ 1) (hc : v (ip u x) ≤ 1)
    (ht : v (sq (det x u)) ≤ 1)
    (hp : v (D.potential x) ≤ 1) (h34 : v (3/4) ≤ 1) (k : E) :
    v (ir (ev (D.l k) x)) ≤ 1 := by
  by_contra! h
  obtain ⟨M,i,j,p⟩ := hg.exists_peak hx hi hp h
  exact p.absurd hl htan hfl h2 hb hc ht hp h34

end TruthMines.Results.Saari.Frame
