import TruthMines.Results.SubWeyl.Solution
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A concrete infinite family over the real quadratic field of discriminant eight

This independent specialization uses the public result and Mathlib's
multiplicative characters. The periods are arbitrary.
There is no input about convergence, analytic continuation, the functional equation,
zeros or exponential sums in this example.
-/

noncomputable section

namespace TruthMines.Results.SubWeyl.DiscEight

open Real Word
open scoped ComplexConjugate

def phillips : Word := start.B.A.A.B.A.A.B.A.A.A.B.A

def longer : Word :=
  start.B.A.A.A.B.A.A.B.A.B.A.B.A.A.B.A.B.A.B.A.A.B.A.A.A.B.A

theorem phillips_exponent : phillips.pair.central = 229/1392 := by
  norm_num [phillips,Pair.central,Word.pair,Pair.easy,Pair.A,Pair.B]

theorem longer_exponent : longer.pair.central = 335509/2039436 := by
  norm_num [longer,Pair.central,Word.pair,Pair.easy,Pair.A,Pair.B]

theorem improvement : (335509:ℝ)/2039436 < 229/1392 ∧
    (229:ℝ)/1392 = 1/6 - 1/464 := by norm_num


abbrev Char (q : NonzeroIdeal) := MulChar (R ⧸ q.val) ℂ

def RayCharacter (q : NonzeroIdeal) (χ : Char q) :=
  ∀ v : Rˣ, χ (Ideal.Quotient.mk q.val (v:R)) = 1

variable {q : NonzeroIdeal}

theorem unit_fixed {χ : Char q} (h : RayCharacter q χ) : Invariant q χ := by
  intro v z
  rw [map_mul,map_mul,h,one_mul]

theorem mul_bound [Fintype (R ⧸ q.val)] (χ : Char q) (x : R ⧸ q.val) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨v,rfl⟩ := hx
    classical
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity v)).le
  · rw [χ.map_nonunit hx,norm_zero]
    exact zero_le_one

theorem rows (hq : 0 < index q.val) {N : ℕ} (χ : Fin N → Char q)
    (hi : Function.Injective χ) (hχ : ∀ i, RayCharacter q (χ i)) :
    OrthogonalRows q (fun i => χ i) := by
  classical
  have hn : Nat.card (R ⧸ q.val) ≠ 0 := hq.ne'
  let := Nat.finite_of_card_ne_zero hn
  let := Fintype.ofFinite (R ⧸ q.val)
  have he : Fintype.card (R ⧸ q.val) = index q.val := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  refine ⟨fun i => unit_fixed (hχ i),?_,?_⟩
  · intro i
    rw [residueNorm,Real.sqrt_le_one,tsum_fintype,div_le_iff₀ (by positivity),one_mul]
    calc
      _ ≤ ∑ _ : R ⧸ q.val, (1:ℝ)^2 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (mul_bound _ _) _
      _ = _ := by simp [he]
  · intro i k hik
    have hne : χ i * (χ k)⁻¹ ≠ 1 := by
      rw [← div_eq_mul_inv,Ne,div_eq_one]
      exact hi.ne hik
    rw [tsum_fintype]
    simpa only [MulChar.mul_apply,← MulChar.star_apply',Complex.star_def] using
      MulChar.sum_eq_zero_of_ne_one hne

/-- The sub-Weyl bound for all ordinary finite ray characters, each
taken once. The values are zero on nonunits of the residue ring. -/
def WholeFamily (L : Values) (δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ q : NonzeroIdeal, ∀ j : ℤ, j ≠ 0 → ∀ t : ℝ,
    ∀ (N : ℕ) (χ : Fin N → Char q), Function.Injective χ → (∀ i, RayCharacter q (χ i)) →
      (∑ i, ‖L q (χ i) j (1/2 + t*Complex.I)‖^2) ≤ (D * rayBound δ ε q j t)^2

theorem realized :
    ∃ ψ : Ideal R →*₀ ℂ,
      (∀ z : R, z ≠ 0 → ψ (Ideal.span {z}) =
        absPower (beta u₀ 1) (x₁ z) * absPower (-beta u₀ 1) (x₂ z)) ∧
      (∀ I : Ideal R, I ≠ ⊥ → ‖ψ I‖ = 1) ∧
      (∃ I J : Ideal R, index I = 7 ∧ index J = 7 ∧
        ∀ n : ℕ, n ≠ 0 → ψ I ^ n ≠ ψ J ^ n) ∧
      ∃ g : NonzeroIdeal → R, (∀ I, Ideal.span {g I} = I.val) ∧
      ∃ L : Values, Continues ψ g L ∧ WholeFamily L (335509/2039436) := by
  obtain ⟨ψ,h₁,h₂,h₃,hq,_,g,hg,L,hL,h⟩ := raySubWeyl
  refine ⟨ψ,h₁,h₂,h₃,g,hg,L,hL,?_⟩
  rw [← longer_exponent]
  intro ε hε
  obtain ⟨D,hD,h⟩ := h longer ε hε
  exact ⟨D,hD,fun q j hj t N χ hi hχ => (h q j hj t).2 N _ (rows (hq q) χ hi hχ)⟩

/-- The trivial modulus gives the original series over every ideal,
with no Euler factor deleted. -/
def trivialMod : NonzeroIdeal := ⟨⊤,top_ne_bot⟩

theorem index_one : index trivialMod.val = 1 := Submodule.cardQuot_top _ _

theorem mass_one : residueNorm trivialMod (fun _ => 1) = 1 := by
  have h : Nat.card (R ⧸ trivialMod.val) = 1 := index_one
  let := Nat.finite_of_card_ne_zero (show Nat.card (R ⧸ trivialMod.val) ≠ 0 by simp [h])
  let := Fintype.ofFinite (R ⧸ trivialMod.val)
  rw [Nat.card_eq_fintype_card] at h
  simp [residueNorm,tsum_fintype,h,index_one]

theorem ordinary :
    ∃ ψ : Ideal R →*₀ ℂ,
      (∀ z : R, z ≠ 0 → ψ (Ideal.span {z}) =
        absPower (beta u₀ 1) (x₁ z) * absPower (-beta u₀ 1) (x₂ z)) ∧
      (∀ I : Ideal R, I ≠ ⊥ → ‖ψ I‖ = 1) ∧
      (∃ I J : Ideal R, index I = 7 ∧ index J = 7 ∧
        ∀ n : ℕ, n ≠ 0 → ψ I ^ n ≠ ψ J ^ n) ∧
      ∃ L : ℤ → ℂ → ℂ,
        (∀ j, j ≠ 0 → Differentiable ℂ (L j) ∧
          ∀ s : ℂ, 1 < s.re → HasSum (idealTerm ψ j s) (L j s)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧
          ∀ j : ℤ, j ≠ 0 → ∀ t : ℝ,
            ‖L j (1/2 + t*Complex.I)‖ ≤ D * (height u₀ j t)^(335509/2039436+ε) := by
  obtain ⟨ψ,h₁,h₂,h₃,_,_,g,_,L,hL,h⟩ := raySubWeyl
  let a : Coefficients trivialMod := fun _ => 1
  have ha : Invariant trivialMod a := fun _ _ => rfl
  refine ⟨ψ,h₁,h₂,h₃,L trivialMod a,?_,?_⟩
  · intro j hj
    obtain ⟨hd,hs⟩ := hL _ _ ha j hj
    exact ⟨hd,fun s h' => (hs s h').congr_fun (fun _ => (one_mul _).symm)⟩
  intro ε hε
  obtain ⟨D,hD,hd⟩ := h longer ε hε
  rw [longer_exponent] at hd
  refine ⟨2*D,by positivity,fun j hj t => ?_⟩
  have ht := (hd trivialMod j hj t).1 _ ha
  simp only [a,mass_one,one_mul,rayBound,index_one,Nat.cast_one,Real.sqrt_one] at ht
  have hH : 1 ≤ height u₀ j t := one_le_mul_of_one_le_of_one_le
    (by linarith [abs_nonneg (angleFreq u₀ j-t)]) (by linarith [abs_nonneg (-angleFreq u₀ j-t)])
  have hm := Real.one_le_rpow hH (by norm_num : (0:ℝ) ≤ 335509/2039436)
  have hp := zero_lt_one.trans_le hH
  refine ht.trans ?_
  rw [Real.rpow_add hp]
  have he := mul_le_mul_of_nonneg_right (add_le_add_left hm ((height u₀ j t)^(335509/2039436:ℝ)))
    (Real.rpow_nonneg hp.le ε)
  exact (mul_le_mul_of_nonneg_left he hD.le).trans_eq (by ring)

end TruthMines.Results.SubWeyl.DiscEight
