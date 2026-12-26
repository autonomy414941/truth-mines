module

public import TruthMines.Results.DeligneEulerSums.Arithmetic
public import TruthMines.Results.DeligneEulerSums.LevelTwo

/-!
# Numerical independence of Deligne's level-two Euler sums

The sign is on the largest summation variable. The order used for Lyndon
words of odd positive integers is the reverse of their numerical order.
The linear theorem uses *all* strings of odd positive integers, including
the empty string, and places no restriction on the power of π.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence Curves PadicLogarithms
open MixedTate.Hoffman Actor Arithmetic

def logTwo : LogData Q Unit where
  alpha _ := ⟨2, by simp⟩
  mem _ := show (2:ℂ) ∈ Q by simp
  ell _ := minusOne.path.val [true]
  exp_ell _ := minusOne_Y

theorem two_free : ∀ a : Unit → ℤ, ∏ i, logTwo.alpha i ^ a i = 1 → a = 0 := by
  intro a h
  funext i
  cases i
  have e : logTwo.alpha () ^ a () = 1 := by simpa using h
  have ee := congrArg (algebraMap qbar ℂ) e
  rw [map_zpow₀,map_one] at ee
  change (2:ℂ) ^ a () = 1 at ee
  have he : (2:ℝ) ^ a () = 1 := by simpa [norm_zpow] using congrArg norm ee
  exact (zpow_eq_one_iff_right₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mp he

theorem levelTwo : EndpointData associator minusOne.path.val where
  shuffle := minusOne.traverse.shuffle
  distribution := minusOne_distribution
  rational := ⟨1/2, minusOne_X⟩
  specialize T := by
    obtain ⟨K,hK,hi,hT⟩ := parameter_field T
    obtain ⟨r,k,u,v,h⟩ := minusOne.motion (by simp [minusOne]) hi logTwo
      (by intro i e; have h2 : (2:ℂ) = 1 := congrArg Subtype.val e; norm_num at h2) two_free
    refine ⟨Gamma,inferInstance,inferInstance,r,k,Unit ⊕ K,u,v,stabilizer r K,
      h.joint,?_,fun _ hs => hs.1,?_,?_⟩
    · obtain ⟨D,hd,hpre⟩ := h.prescribed
      obtain ⟨s,hs,hb⟩ := hpre (fun _ => 1)
      obtain ⟨hu,hv⟩ := hb ()
      refine ⟨s,.inl (),hs,hu,?_⟩
      rw [hv,hu,Nat.cast_one,mul_one]
      exact fun he => (mul_ne_zero period_ne (Nat.cast_ne_zero.mpr hd.ne')) (add_eq_left.mp he)
    · intro s hs
      obtain ⟨n,hn,he⟩ := fixes_power K s.val
      exact ⟨n,hn,by
        change r.χ (s^n) = 1 ∧ (s^n).val ∈ GK K
        rw [map_pow,hs,one_pow]
        exact ⟨rfl,he⟩⟩
    · exact fun s hs a ha => ⟨.inr ⟨_,hT a ha⟩, h.fixed s hs.2 _⟩

/-- Joint algebraic independence of π, log 2, the odd zeta values starting
at 3, and the higher-depth alternating sums on the odd Lyndon words. -/
theorem algebraicIndependent_classical_proof : AlgebraicIndependent qbar classicalValues :=
  levelTwo.independent_classical

/-- Joint algebraic independence of π and the signed sums on the odd Lyndon words. -/
theorem algebraicIndependent_alternating_proof : AlgebraicIndependent qbar alternating :=
  levelTwo.independent_alternating

/-- Linear independence of all the signed sums over the algebraic numbers
with the Tate period adjoined. -/
theorem linearIndependent_euler_proof : LinearIndependent tateField fun i : OddIndex => euler i.val :=
  levelTwo.independent_sums

/-- Linear independence over the algebraic numbers of all products of
a nonnegative power of π and a signed sum on any odd string. -/
theorem linearIndependent_products_proof : LinearIndependent qbar products :=
  levelTwo.independent_products

end TruthMines.Results.DeligneEulerSums
