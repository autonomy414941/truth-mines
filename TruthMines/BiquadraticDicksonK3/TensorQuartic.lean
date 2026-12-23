module

public import TruthMines.BiquadraticDicksonK3.TwoRadicals
public import TruthMines.BiquadraticDicksonK3.Degree
public import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The quartic of the two independent eigenvalue ratios

For traces s = r + 1/r and t = u + 1/u the four roots are
r^±¹ u^±¹. A root w recovers both square roots by rational
expressions in w. Independent discriminants therefore imply
irreducibility over the ground field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

open Polynomial

variable {K L : Type*} [Field K] [Field L]

def tensorPoly (s t : K) : K[X] :=
  X^4 - C (s*t) * X^3 + C (s^2+t^2-2) * X^2 - C (s*t) * X + 1

def tensorValue (s t w : K) : K :=
  w^4 - s*t*w^3 + (s^2+t^2-2)*w^2 - s*t*w + 1

theorem tensor_degree (s t : K) : (tensorPoly s t).natDegree = 4 := by
  unfold tensorPoly
  compute_degree!

theorem tensor_monic (s t : K) : (tensorPoly s t).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 4 (tensor_degree s t).le
  simp only [tensorPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num

theorem tensor_roots {r u : K} (hr : r ≠ 0) (hu : u ≠ 0) :
    tensorPoly (r+r⁻¹) (u+u⁻¹) =
      (X-C (r*u)) * (X-C (r*u⁻¹)) * (X-C (r⁻¹*u)) * (X-C (r⁻¹*u⁻¹)) := by
  have hpair (a : K) :
      (X-C (a*u)) * (X-C (a*u⁻¹)) = X^2 - C a * C (u+u⁻¹)*X + C a^2 := by
    have hf : C u * C u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
    simp only [map_add, map_mul]
    linear_combination (C a)^2 * hf
  rw [mul_assoc ((X-C (r*u)) * (X-C (r*u⁻¹))), hpair, hpair]
  have he : C r * C r⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hr, map_one]
  rw [tensorPoly, map_mul, map_sub, map_add C ((r+r⁻¹)^2), map_pow, map_pow,
    map_ofNat, map_add C r]
  linear_combination ((2-C (u+u⁻¹)^2)*X^2+C (u+u⁻¹)*(C r+C r⁻¹)*X-(1+C r*C r⁻¹))*he

theorem no_fixed {s t w : K} (h : tensorValue s t w = 0) (hst : s^2 ≠ t^2) :
    w^2 - 1 ≠ 0 := by
  intro e
  have v : s-t*w = 0 := by
    apply sq_eq_zero_iff.mp
    unfold tensorValue at h
    linear_combination h - (w^2-s*t*w+s^2-1)*e
  exact hst (by rw [sub_eq_zero.mp v, mul_pow, sub_eq_zero.mp e, mul_one])

def recover (s t w : K) := (s*(w^2+1) - 2*t*w)/(w^2-1)

theorem recover_sq {s t w : K} (h : tensorValue s t w = 0) (hn : w^2-1 ≠ 0) :
    recover s t w ^ 2 = s^2-4 := by
  rw [recover, div_pow, div_eq_iff (pow_ne_zero _ hn)]
  unfold tensorValue at h
  linear_combination 4*h

theorem different {s t : K} (h : ¬IsSquare ((s^2-4)*(t^2-4))) : s^2 ≠ t^2 := by
  intro e
  exact h ⟨t^2-4, by rw [e]⟩

variable [CharZero K]

theorem tensor_independent [Algebra K L] {s t : K}
    (ha : ¬IsSquare (s^2-4)) (hb : ¬IsSquare (t^2-4))
    (hc : ¬IsSquare ((s^2-4)*(t^2-4))) {w : L} (hw : aeval w (tensorPoly s t) = 0) :
    let a := algebraMap K L s
    let b := algebraMap K L t
    let u := recover a b w
    let v := recover b a w
    LinearIndependent K ![(1:L), u, v, u*v] := by
  let i := algebraMap K L
  have h : tensorValue (i s) (i t) w = 0 := by
    simpa [tensorPoly, tensorValue, i, map_ofNat] using hw
  have h' : tensorValue (i t) (i s) w = 0 := by
    unfold tensorValue at h ⊢
    linear_combination h
  have hn := no_fixed h (by rw [← map_pow, ← map_pow]; exact i.injective.ne (different hc))
  have hu : recover (i s) (i t) w ^ 2 = i (s^2-4) := by
    rw [recover_sq h hn, map_sub, map_pow, map_ofNat]
  have hv : recover (i t) (i s) w ^ 2 = i (t^2-4) := by
    rw [recover_sq h' hn, map_sub, map_pow, map_ofNat]
  dsimp only
  rw [Fintype.linearIndependent_iff]
  intro g he
  have e := four_over i ha hb hc hu hv (a := g 0) (b := g 1) (c := g 2) (d := g 3) (by
    simp [Fin.sum_univ_four, Algebra.smul_def] at he
    unfold i
    linear_combination he)
  intro j
  fin_cases j
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2

theorem tensor_irreducible {s t : K} (ha : ¬IsSquare (s^2-4)) (hb : ¬IsSquare (t^2-4))
    (hc : ¬IsSquare ((s^2-4)*(t^2-4))) : Irreducible (tensorPoly s t) := by
  have hm := tensor_monic s t
  have hd := tensor_degree s t
  have hn : ¬IsUnit (tensorPoly s t) := by
    intro e
    have v := natDegree_eq_zero_of_isUnit e
    simp [hd] at v
  obtain ⟨f,hf,hi,hdiv⟩ := exists_monic_irreducible_factor _ hn
  let _ : Fact (Irreducible f) := ⟨hi⟩
  let _ : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  have hr : aeval (AdjoinRoot.root f) (tensorPoly s t) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hdiv
  have h := (tensor_independent ha hb hc hr).fintype_card_le_finrank
  rw [Fintype.card_fin, (AdjoinRoot.powerBasis hi.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at h
  rw [eq_of_monic_of_dvd_of_natDegree_le hf hm hdiv (hd.le.trans h)]
  exact hi

end Sample


end TruthMines.BiquadraticDicksonK3
