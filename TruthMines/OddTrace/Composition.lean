module

public import TruthMines.OddTrace.PushPull

/-!
# Norm-five action on rational forms

The actual trace after pullback in either direction sends the
double-plane volume form to a constant multiple of the other volume
form. Pullback and trace along the transpose therefore give the
specified real quadratic scalar.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open Branch Cover

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L] [Algebra F L]
  {v j l ζ : F} {a : Surface (algebraMap F L v) (algebraMap F L j)}
  {b : Surface (algebraMap F L v) (algebraMap F L l)}

theorem act_formula (hj : j^2 = 1) (hl : l^2 = 1) (he : l = -j)
    (hv : v^2 ≠ 4) (hζ : IsPrimitiveRoot ζ 5)
    {i : ℤ} (hi : ¬ (5:ℤ) ∣ 2*i) (h : Incident ((algebraMap F L ζ)^i) a b)
    (hx : Transcendental F a.x) (s : F) (d : degree F a b = 2) :
    act a b d (volume b s) = constant F a (Characters.beta (ζ^i)) • volume a s := by
  obtain ⟨c,hc,ec⟩ := ratio_and_trace hj hl he hv hζ hi h hx s
  exact (act_ratio a b d s hc).trans
    (congrArg (fun t => t • volume a s) ec)

theorem act_product (hj : j^2 = 1) (hl : l^2 = 1) (he : l = -j)
    (hv : v^2 ≠ 4) (hζ : IsPrimitiveRoot ζ 5)
    (h : Incident ((algebraMap F L ζ)^(2:ℤ)) a b)
    (hx : Transcendental F a.x) (s : F)
    (d : degree F a b = 2) (e : degree F b a = 2) :
    act a b d (act b a e (volume a s)) =
      constant F a (place hζ (multiplier ℚ)) • volume a s := by
  have hi : ¬ (5:ℤ) ∣ 2*2 := by decide
  have hy := (bidegree hj hl hv hζ hi h hx).1
  have h' := hζ.map_of_injective (algebraMap F L).injective
  have hrev := (incident_reverse h' (mapped_square hj) (mapped_square hl) hi a b).mp h
  have hej : j = -l := by rw [he,neg_neg]
  have h₁ := act_formula hj hl he hv hζ hi h hx s d
  have h₂ := act_formula hl hj hej hv hζ (i := -2) (by decide) hrev hy s e
  rw [h₂,act_smul,h₁,smul_smul,mul_comm,← map_mul,product_value hζ]

theorem act_nonzero (hj : j^2 = 1) (hl : l^2 = 1) (he : l = -j)
    (hv : v^2 ≠ 4) (hζ : IsPrimitiveRoot ζ 5)
    (h : Incident ((algebraMap F L ζ)^(2:ℤ)) a b)
    (hx : Transcendental F a.x) (s : F) (hn : volume a s ≠ 0)
    (d : degree F a b = 2) (e : degree F b a = 2) :
    act a b d (act b a e (volume a s)) ≠ 0 ∧ volume b s ≠ 0 := by
  have hm : multiplier ℚ ≠ 0 := by
    intro hz
    have hz' := congrArg QuadraticAlgebra.re hz
    norm_num [multiplier] at hz'
  have h₁ := (map_ne_zero_iff (place hζ) (place hζ).injective).mpr hm
  have h₂ := (map_ne_zero_iff (constant F a) (constant F a).injective).mpr h₁
  have h₃ : act a b d (act b a e (volume a s)) ≠ 0 :=
    (act_product hj hl he hv hζ h hx s d e).trans_ne (smul_ne_zero h₂ hn)
  refine ⟨h₃,?_⟩
  have hi : ¬ (5:ℤ) ∣ 2*2 := by decide
  intro hz
  apply h₃
  have hy := (bidegree hj hl hv hζ hi h hx).1
  have h' := hζ.map_of_injective (algebraMap F L).injective
  have hrev := (incident_reverse h' (mapped_square hj) (mapped_square hl) hi a b).mp h
  have hej : j = -l := by rw [he,neg_neg]
  rw [act_formula hl hj hej hv hζ (i := -2) (by decide) hrev hy s e,hz,smul_zero,map_zero]

end Transfer

end Twist

end

end TruthMines.OddTrace
