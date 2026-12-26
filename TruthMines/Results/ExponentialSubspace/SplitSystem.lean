module

public import TruthMines.Results.ExponentialSubspace.Moments

/-! # Spectral and analytic identities for the lifted system -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module Finset
open scoped Nat

variable {ι : Type} {s : Finset ℂ}

private lemma scalar_modes (v : space s) (k n : ℕ) :
    (coefficient s k ((backward s ^ n) v) : ℂ) =
      ∑ z : s, (v.val (Pi.single z.val 1) * z.val^k) * (-z.val)^n := by
  rw [coefficient_cast, backward_pow, Supported.expand v.property.1]
  exact sum_congr rfl fun _ _ => by ring

private lemma negative_modes (s : Finset ℂ) (c : s → ℂ) :
    ∃ c' : (s.image Neg.neg) → ℂ, ∀ n : ℕ,
      (∑ z : s, c z * (-z.val)^n) = ∑ z, c' z * z.val^n := by
  let e : s ≃ (s.image Neg.neg) :=
    { toFun z := ⟨-z.val, mem_image_of_mem _ z.property⟩
      invFun z := ⟨-z.val, by
        obtain ⟨x, hx, he⟩ := mem_image.mp z.property
        simpa [← he] using hx⟩
      left_inv z := Subtype.ext (neg_neg _)
      right_inv z := Subtype.ext (neg_neg _) }
  refine ⟨c ∘ e.symm, fun n => ?_⟩
  rw [← Equiv.sum_comp e (fun z => (c ∘ e.symm) z * z.val^n)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

lemma system_split (ι : Type) [Fintype ι] (s : Finset ℂ) : Split (system ι s) := by
  classical
  intro f
  let J := ι × Fin s.card
  let T : (ι → space s) →ₗ[ℚ] (J → ℚ) :=
    LinearMap.pi fun j => (coefficient s j.2.val).comp (LinearMap.proj j.1)
  have ht : Function.Injective T := by
    intro v w h
    exact funext fun i => moments_injective s (funext fun k => congrFun h (i,k))
  let a := fun j => f (T.leftInverse (Pi.basisFun ℚ J j))
  have he (v : ι → space s) : (f v : ℂ) =
      ∑ j : J, (coefficient s j.2.val (v j.1) : ℂ) * (a j : ℂ) := by
    have hh := expand (Pi.basisFun ℚ J) (f.comp T.leftInverse) (T v)
    rw [LinearMap.comp_apply, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr ht)] at hh
    rw [hh, Rat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Rat.cast_mul, Basis.coord_apply, Pi.basisFun_repr]
    rfl
  refine ⟨s.image Neg.neg, fun v => ?_⟩
  let c (z : s) := ∑ j : J, ((v j.1).val (Pi.single z.val 1) * z.val^j.2.val) * (a j : ℂ)
  obtain ⟨c', hc'⟩ := negative_modes s c
  refine ⟨c', fun n => ?_⟩
  rw [he, ← hc']
  simp only [system_pow, scalar_modes, sum_mul, c]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma translate_back (v : space s) :
    HasSum (fun n : ℕ => ((backward s ^ n) v).val Complex.exp / n !)
      (coefficient s 0 v : ℂ) := by
  have he (z : s) : HasSum (fun n : ℕ =>
      v.val (Pi.single z.val 1) * ((-z.val)^n * Complex.exp z.val) / n !)
      (v.val (Pi.single z.val 1)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-z.val)
    rw [← Complex.exp_eq_exp_ℂ] at h
    have h' := (h.mul_right (Complex.exp z.val)).mul_left (v.val (Pi.single z.val 1))
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h'
    exact h'.congr_fun fun n => by ring
  have hu := hasSum_sum (s := univ) (fun i _ => he i)
  rw [coefficient_cast, Supported.expand v.property.1]
  simp only [pow_zero, mul_one]
  apply hu.congr_fun
  intro n
  rw [backward_pow, Supported.expand v.property.1, sum_div]

end TruthMines.ExponentialSubspace
