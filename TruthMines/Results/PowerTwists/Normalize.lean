module

public import TruthMines.Results.PowerTwists.Labels

/-!
# Reduction to a monic polynomial

Scaling the abscissa and the value by fixed nonzero integers
changes the height of the twist label by at most fixed factors.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

private lemma simple_scaled {F G : ℚ[X]} {c k : ℚ} (hc : c ≠ 0) (hk : k ≠ 0)
    (hf : F.Separable) (h : ∀ x : ℚ, G.eval (c*x) = k * F.eval x) : G.Separable := by
  let L : ℚ[X] := C c⁻¹ * Polynomial.X
  have he : G = C k * F.comp L := by
    apply Polynomial.funext
    intro x
    rw [eval_mul,eval_C,eval_comp]
    simpa [L,hc] using h (c⁻¹*x)
  rw [he]
  have hu := (isUnit_iff_ne_zero.mpr hk).map (C : ℚ →+* ℚ[X])
  apply ((separable_C k).mpr (isUnit_iff_ne_zero.mpr hk)).mul _ ((isCoprime_zero_right.mpr hu).of_isCoprime_of_dvd_right (dvd_zero _))
  change IsCoprime _ (derivative _)
  rw [derivative_comp,show derivative L = C c⁻¹ by simp [L]]
  apply IsCoprime.mul_right
  · apply IsCoprime.of_isCoprime_of_dvd_left _ (dvd_zero _)
    exact isCoprime_zero_left.mpr ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map C)
  exact IsCoprime.map hf (compRingHom L)

theorem normalize {F : ℤ[X]} {m : ℕ} (hm : 0 < m) (hf : Simple F) (hr : 0 < F.natDegree) :
    ∃ G : ℤ[X], G.Monic ∧ Simple G ∧ G.natDegree = F.natDegree ∧
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ D : ℝ,
      #(labels F m D) ≤ #(labels G m (A*D)) ∧ #(labels G m D) ≤ #(labels F m (B*D)) := by
  let G := F.integralNormalization
  let c : ℚ := F.leadingCoeff
  let a := F.leadingCoeff.natAbs^(F.natDegree-1)
  have hc' := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hr)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast hc'
  have ha : 0 < a := pow_pos (Int.natAbs_pos.mpr hc') _
  have he (x : ℚ) : (ratPoly G).eval (c*x) = c^(F.natDegree-1) * (ratPoly F).eval x := by
    rw [ratPoly,ratPoly,eval_map,eval_map]
    exact integralNormalization_eval₂_leadingCoeff_mul hr (Int.castRingHom ℚ) x
  have he' (x : ℚ) : |(ratPoly G).eval (c*x)| = a * |(ratPoly F).eval x| := by
    rw [he,abs_mul,abs_pow]
    simp only [a,c,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs]
  have h₁ : (ratPoly F).Separable := by
    rwa [ratPoly,← RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ)]
  have h₂ := simple_scaled hc (pow_ne_zero _ hc) h₁ he
  refine ⟨G,monic_integralNormalization (ne_zero_of_natDegree_gt hr),?_,
    natDegree_integralNormalization,a,↑(a^(m-1)),by positivity,by positivity,?_⟩
  · rwa [Simple,RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ)]
  intro D
  constructor
  · apply scale_labels hm ha
    intro x
    exact ⟨c*x,1,zero_lt_one,by rw [he',one_pow,mul_one]⟩
  apply scale_labels hm (pow_pos ha _)
  intro x
  refine ⟨c⁻¹*x,(a:ℚ)⁻¹,by positivity,?_⟩
  have hx := he' (c⁻¹*x)
  rw [mul_inv_cancel_left₀ hc] at hx
  rw [hx,Nat.cast_pow,← mul_assoc,← pow_succ,Nat.sub_add_cancel hm,inv_pow]
  field_simp

end PowerTwists
