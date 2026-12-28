module

public import TruthMines.Results.UniformSquarefree.Specialize
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Cancelling the content and the common part with the derivative -/

@[expose] public section

open Polynomial
noncomputable section
namespace UniformSquarefree

lemma prim_dvd {f q : ℤ[X]} (hd : rat f ∣ rat q) : f.primPart ∣ q := by
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).mpr
  refine dvd_trans ?_ hd
  exact Polynomial.map_dvd _ (dvd_of_mul_left_eq _ f.eq_C_content_mul_primPart.symm)

lemma absorb_content {f q : ℤ[X]} (hd : rat f ∣ rat q) (n : ℕ) :
    f.eval (n : ℤ) ∣ f.content * q.eval (n : ℤ) := by
  obtain ⟨r,rfl⟩ := prim_dvd hd
  have he := congrArg (fun p : ℤ[X] => p.eval (n : ℤ)) f.eq_C_content_mul_primPart
  simp only [eval_mul,eval_C] at he ⊢
  rw [he,← mul_assoc]
  exact dvd_mul_right _ _

def residual (m D : ℕ) : ℕ := m / m.gcd D

lemma factor (m D : ℕ) : m = m.gcd D * residual m D :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_left m D)).symm

lemma strip {m D z r : ℕ} (hm : 0 < m) (h : m^(r+1) ∣ D*z) :
    (residual m D)^(r+1) ∣ z := by
  let b := m.gcd D
  have hb : 0 < b := Nat.gcd_pos_of_pos_left D hm
  let g := residual m D
  let a := residual D m
  have hc : g.Coprime a := by
    unfold a residual
    rw [Nat.gcd_comm D m]
    exact Nat.coprime_div_gcd_div_gcd hb
  apply (hc.pow_left (r+1)).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hb
  have he : b * a = D := by
    unfold b
    rw [Nat.gcd_comm,← factor]
  rw [← mul_assoc,he]
  refine dvd_trans ?_ h
  have he' : b * g = m := (factor m D).symm
  calc b * g ^ (r+1)
    _ ∣ b^(r+1) * g^(r+1) := mul_dvd_mul (dvd_pow_self _ (Nat.succ_ne_zero _)) dvd_rfl
    _ = m^(r+1) := by rw [← mul_pow,he']

lemma reduce_pair {A B : ℤ} (ha : A ≠ 0) :
    ∃ U V W : ℤ, A = U*V ∧ B = U*W ∧ IsCoprime V W := by
  let d := A.gcd B
  obtain ⟨V,hV⟩ := Int.gcd_dvd_left A B
  obtain ⟨W,hW⟩ := Int.gcd_dvd_right A B
  refine ⟨d,V,W,hV,hW,Int.isCoprime_iff_gcd_eq_one.mpr ?_⟩
  have hn : d ≠ 0 := by
    intro he
    change A = (d : ℤ) * V at hV
    exact ha (by simpa [he] using hV)
  have he : d = d * V.gcd W := by
    calc d = ((d : ℤ) * V).gcd ((d : ℤ)*W) := congrArg₂ Int.gcd hV hW
         _ = _ := by rw [Int.gcd_mul_left,Int.natAbs_natCast]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (by rwa [Nat.mul_one,eq_comm])

end UniformSquarefree
