/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.MellinStep
public import TruthMines.Results.TripleProductFiberObstruction.Symbol

/-!
# The actual multiplier is a single Fourier mode in both circles

Use the Tate calculation again after absorbing either unramified
variable into the inducing parameters. The integer shift may depend
on the angular conductor and no common cutoff is required.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open TruthMines.Results.SelfDualConverseSharpness

private lemma gamma_shift (D : InducingData) (χ : BaseChar) (dual : Bool) :
    ∃ n : ℤ, ∀ (w : Twists) (a b : Circle),
      gamma D w dual (χ * unramChar ground (a*b))⁻¹ (1/2) =
        (b : ℂ)^n * gamma D w dual (χ * unramChar ground a)⁻¹ (1/2) := by
  let changeTwist (w : Twists) (a : Circle) (i : Fin 2) :=
    w i * if dual then a else a⁻¹
  have he (w : Twists) (a : Circle) :
      gamma D w dual (χ * unramChar ground a)⁻¹ (1/2) =
        gamma D (changeTwist w a) dual χ⁻¹ (1/2) := by
    unfold gamma
    rw [shift_char,shift_char]
  obtain ⟨n,C,hC⟩ := gamma_prod D dual χ⁻¹ (1/2)
  refine ⟨-((4*n : ℕ) : ℤ),?_⟩
  intro w a b
  rw [he,he,hC,hC,zpow_neg,zpow_natCast,← inv_pow,pow_mul]
  cases dual <;> simp only [changeTwist,Bool.false_eq_true,↓reduceIte,Circle.coe_pow,
    Circle.coe_mul,Circle.coe_inv,mul_inv_rev] <;>
    rw [mul_left_comm _ C,← mul_pow] <;> congr 2 <;> ring

public lemma plain (a : Circle) : (1 : BaseChar) * unramChar ground a = unramChar ground a := by
  apply SmoothChar.ext
  apply MonoidHom.ext
  exact fun x => one_mul ((unramChar ground a).toHom x)

public lemma symbol_mode (D : InducingData) (χ : Angular) :
    ∃ L m : ℤ, ∀ (p : Label) (z : Torus),
      symbol D Angular.char p (χ,z) =
        symbol D Angular.char p (χ,1) * frequency L m z := by
  obtain ⟨L,hL⟩ := gamma_shift D 1 true
  obtain ⟨m,hm⟩ := gamma_shift D χ.char false
  simp only [plain] at hL
  refine ⟨L + L,m,?_⟩
  intro p z
  specialize hm (twists p) 1 z.1
  rw [one_mul] at hm
  unfold symbol hankelMultiplier frequency
  simp only [Prod.fst_one,Prod.snd_one,mul_one]
  rw [hL,hL,hm,zpow_add₀ z.2.coe_ne_zero]
  ring

public lemma symbol_equal (D : InducingData) (χ : Angular)
    (x y : Circle) (s : Side) :
    symbol D Angular.char (x,s) (χ,1) = symbol D Angular.char (y,s) (χ,1) := by
  apply hankel_fiber D
  unfold twists
  rw [inducing_mul,inducing_mul]

end TruthMines.Results.TripleProductFiberObstruction.Chart
