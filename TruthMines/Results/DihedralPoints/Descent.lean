module

public import TruthMines.Results.DihedralPoints.Divisibility
public import TruthMines.Results.DihedralPoints.IntegralLift

/-!
# Descent to finitely many power maps

The multiplier and its norm are bounded independently of the solution
height. No factorization in the order is used.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra

noncomputable section

namespace DihedralPoints

variable {f : Form} {z k A : ℕ} {w α F : O f}

def Represents (k : ℕ) (F α : O f) : Prop :=
  ∃ θ : K f, embed f F * θ^k = embed f α

structure Admissible (k : ℕ) (F : O f) (A : ℕ) : Prop where
  pos : 0 < A
  bound : A ≤ 1 + disc f
  norm : N f F = f.a * f.c * A^k

lemma Admissible.ne_zero (h : Admissible k F A) : F ≠ 0 := by
  intro e
  have hn := h.norm
  have h0 : N f 0 = 0 := by simp [N]
  rw [e,h0] at hn
  exact (Nat.mul_pos (Nat.mul_pos f.ha f.hc) (pow_pos h.pos k)).ne hn

lemma multiplier_norm (hz : 0 < z)
    (ha : N f α = f.a * f.c * z^k)
    (hw : N f w = z * A)
    (he : α * star w ^ k = (z : O f)^k * F) :
    N f F = f.a * f.c * A^k := by
  have hn := congrArg (N f) he
  rw [N_mul,N_mul,N_pow,N_pow,N_nat,N_star,ha,hw,mul_pow,← pow_mul,pow_mul] at hn
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos hz 2) k)
  rw [← hn]
  rw [← pow_mul,mul_comm 2,pow_mul]
  ring

lemma represented (hz : 0 < z) (hp : 0 < A)
    (hw : N f w = z * A)
    (he : α * star w ^ k = (z : O f)^k * F) :
    Represents k F α := by
  have hw' : embed f (star w) * embed f w = (z : K f) * A := by
    have hh := congrArg (embed f) (N_prod f w)
    rw [hw,map_mul,map_natCast,Nat.cast_mul] at hh
    exact (mul_comm ..).trans hh.symm
  have hz' : (z : K f) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  have ha' : (A : K f) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hh := congrArg (embed f) he
  rw [map_mul,map_mul,map_pow,map_pow,map_natCast] at hh
  refine ⟨embed f w / A, ?_⟩
  rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ ha')]
  apply mul_left_cancel₀ (pow_ne_zero k hz')
  rw [← mul_assoc,← hh, mul_assoc (embed f α),← mul_pow, hw',mul_pow]
  ring

theorem descent (hk : 0 < k) {B : ℝ} (h : Signed f k B α) :
    ∃ (F : O f) (A : ℕ), Admissible k F A ∧ Represents k F α := by
  obtain ⟨x,y,z,h,_,rfl⟩ := h
  obtain ⟨w,t,q,hw,hn,he⟩ := short (pack f x y) h.pos (h.yz hk)
  have hd : z^k ∣ N f (pack f x y) := h.norm ▸ dvd_mul_left _ _
  obtain ⟨A,hA⟩ := norm_dvd he ((dvd_pow_self _ hk.ne').trans hd)
  obtain ⟨F,hF⟩ := power_dvd he hd
  have hp : 0 < A := Nat.pos_of_mul_pos_left (hA ▸ N_nonzero f hw : 0 < z*A)
  have hl : A ≤ 1 + disc f := by
    rw [hA, mul_comm z] at hn
    exact Nat.le_of_mul_le_mul_right hn h.pos
  exact ⟨F,A,⟨hp,hl,multiplier_norm h.pos h.norm hA hF⟩,represented h.pos hp hA hF⟩

end DihedralPoints
