import TruthMines.CubicSurfaces.Forms
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! # Integral tangent vectors modulo a prime -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

def jet (F : Form) (x v : Point) := ∑ i, v i * part F i x

lemma jet_mul_X (p : Form) (x v : Point) (j : Fin 4) :
    jet (p * X j) x v = jet p x v * x j + v j * eval x p := by
  simp only [jet,part,pderiv_mul,map_add,map_mul,eval_X,mul_add,sum_add_distrib,sum_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => (mul_assoc _ _ _).symm) ?_
  rw [sum_eq_single j]
  · simp
  · intro i _ h
    simp [pderiv_X,Ne.symm h]
  · simp

lemma taylor (F : Form) (x v : Point) (q : ℤ) :
    ∃ t : ℤ, eval (fun i => x i + q * v i) F = eval x F + q * jet F x v + q^2 * t := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp [jet,part]⟩
  | add p r hp hr =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hr
    refine ⟨a+b,?_⟩
    rw [map_add,ha,hb,map_add,show jet (p+r) x v = jet p x v + jet r x v by
      simp only [jet,part,map_add,mul_add,sum_add_distrib]]
    ring
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a*(x i + q*v i) + v i * jet p x v,?_⟩
    rw [map_mul,eval_X,ha,map_mul,eval_X,jet_mul_X]
    ring

variable {q : ℕ} [Fact q.Prime] {x y v : Point}

lemma jet_mod {F : Form} {n : ℕ} (h : F.IsHomogeneous n)
    (hx : eval x F = 0) (hy : eval y F = 0) (hw : (y 3 : ZMod q) ≠ 0)
    (hv : ∀ i, x 3 * y i - y 3 * x i = q * v i) :
    (jet F x v : ZMod q) = 0 := by
  obtain ⟨t,ht⟩ := taylor F (fun i => y 3 * x i) v q
  rw [show (fun i => y 3 * x i + q * v i) = (fun i => x 3 * y i) from
    funext fun i => by rw [← hv i]; ring,scale_eval h,scale_eval h,hy,hx,
    mul_zero,mul_zero,zero_add] at ht
  have he : jet F (fun i => y 3 * x i) v = y 3 ^ (n-1) * jet F x v := by
    unfold jet part
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [scale_eval h.pderiv,mul_left_comm]
  rw [he,pow_two,mul_assoc (q : ℤ) q t,← mul_add] at ht
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hz := congrArg (Int.castRingHom (ZMod q)) ((mul_eq_zero.mp ht.symm).resolve_left hq)
  simpa [pow_ne_zero _ hw] using hz

end CubicSurfaces
