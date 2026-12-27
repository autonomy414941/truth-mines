/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Alternation

/-!
# Complementation in a rectangle

Reversing the columns of both alternants leaves the same sign.
We cancel at distinct roots only, then use continuity on the torus.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Filter Topology

private lemma mirror {m l : B → ℕ} {t : ℕ} (h : ∀ j, m j.rev + l j = t)
    (z : B → ℂ) (hz : ∀ i, z i ≠ 0) :
    MvPolynomial.eval (fun i => (z i)⁻¹) (polynomialAlternant l) =
      (∏ i, (z i)⁻¹ ^ (t+2)) *
      ((((Equiv.Perm.sign (Fin.revPerm (n := 3))) : ℤˣ) : ℤ) *
        MvPolynomial.eval z (polynomialAlternant m)) := by
  rw [eval_polynomialAlternant_eq_det,eval_polynomialAlternant_eq_det,
    ← Matrix.det_permute',← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply,Matrix.submatrix_apply,id_eq,Fin.revPerm_apply]
  have hj : t + 2 = (l j + descentExponents j) + (m j.rev + descentExponents j.rev) := by
    have := h j
    simp only [descentExponents,Fin.val_rev]
    have hj : j.val < 3 := j.isLt
    omega
  rw [hj,pow_add _ (l j + _) (m j.rev + _),inv_pow (z i) (m j.rev + _),mul_assoc,inv_mul_cancel₀
    (pow_ne_zero _ (hz i)),mul_one]

private lemma complement_distinct (m l : SchurPartition 3) (t : ℕ)
    (h : ∀ j, m.val j.rev + l.val j = t)
    (z : B → ℂ) (hz : ∀ i, z i ≠ 0) (hi : Function.Injective z) :
    MvPolynomial.eval (fun i => (z i)⁻¹) (schurPolynomial l) =
      (∏ i, (z i)⁻¹ ^ t) * MvPolynomial.eval z (schurPolynomial m) := by
  have hn : MvPolynomial.eval (fun i => (z i)⁻¹) (polynomialAlternant 0) ≠ 0 := by
    rw [eval_polynomialAlternant_zero_eq_sign_vandermonde]
    exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign (Fin.revPerm (n := 3))).ne_zero)
      (Matrix.det_vandermonde_ne_zero_iff.mpr (inv_injective.comp hi))
  apply mul_left_cancel₀ hn
  rw [← map_mul,← schurPolynomial_bialternant,mirror h z hz,
    mirror (m := 0) (l := 0) (t := 0) (fun _ => rfl) z hz,
    schurPolynomial_bialternant,map_mul]
  simp only [pow_add,Finset.prod_mul_distrib,pow_zero,one_mul]
  ring

public lemma complement (m l : SchurPartition 3) (t : ℕ)
    (h : ∀ j, m.val j.rev + l.val j = t)
    (z : B → ℂ) (hz : ∀ i, z i ≠ 0) :
    MvPolynomial.eval (fun i => (z i)⁻¹) (schurPolynomial l) =
      (∏ i, (z i)⁻¹ ^ t) * MvPolynomial.eval z (schurPolynomial m) := by
  obtain ⟨d,hi,_,hd⟩ := exists_injective_approx z (norm_le_pi_norm z) (lt_add_one _)
  have hc := tendsto_pi_nhds.mp hd
  have he : ∀ᶠ n in atTop, ∀ i, d n i ≠ 0 :=
    eventually_all.mpr fun i => (hc i).eventually_ne (hz i)
  have hv : Tendsto (fun n i => (d n i)⁻¹) atTop (𝓝 fun i => (z i)⁻¹) :=
    tendsto_pi_nhds.mpr fun i => (hc i).inv₀ (hz i)
  have hp : Tendsto (fun n => ∏ i, (d n i)⁻¹ ^ t) atTop (𝓝 (∏ i, (z i)⁻¹ ^ t)) :=
    tendsto_finsetProd _ fun i _ => ((hc i).inv₀ (hz i)).pow t
  exact tendsto_nhds_unique_of_eventuallyEq
    (((MvPolynomial.continuous_eval _).tendsto _).comp hv)
    (hp.mul (((MvPolynomial.continuous_eval _).tendsto _).comp hd))
    (he.mono fun n hn => complement_distinct m l t h (d n) hn (hi n))

end TruthMines.Results.TripleProductBasic
