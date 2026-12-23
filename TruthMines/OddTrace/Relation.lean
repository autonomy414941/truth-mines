module

public import TruthMines.OddTrace.GenericSupport

/-!
# A principal-divisor identity for the actual transpose composite

Use the coefficient functions of the prime cycle and its transpose on
the product scheme. On the geometric generic fiber the return A
satisfies A²-5A+5 on degree-zero divisors, modulo explicit principal
divisors on the complete curve.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial AlgebraicGeometry Branch Divisors
open scoped Classical

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  {P : k[X]} {j l : k}

def Relation (s : F) (L : Type*) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    (Γ : AlgebraicCycle (product P j l) ℤ) (Γ' : AlgebraicCycle (product P l j) ℤ) : Prop :=
  ∃ (d : FiniteRows s L Γ) (e : FiniteRows s L Γ'),
  ∀ z : FiberCycles P s L j, Above F z → Divisors.degree _ _ z = 0 →
    let A := (operator e).comp (operator d)
    Principal (A (A z) - 5 • A z + 5 • z)

variable [CharZero k] [CharZero F] [CharZero L] [IsAlgClosed L]
  {s : F} {a : Point P j s L} {b : Point P l s L} {ζ : k}

theorem on_generic (hs : Transcendental k s) (hj : j^2 = 1) (hl : l^2 = 1)
    (hv : (aeval s P)^2 ≠ 4) (hζ : IsPrimitiveRoot ζ 5)
    {i : ℤ} (hi : ¬ (5:ℤ) ∣ 2*i) (ha : Transcendental F a.x)
    (h : Incident ((algebraMap k L ζ)^i) a b) (d : FiniteRows s L (cycle a b))
    {z : FiberCycles P s L j} (hz : Above F z) :
    let f := link (hζ.map_of_injective (algebraMap k L).injective)
      (algebraMap F L (aeval s P)) (mapped_square (mapped_square hj))
      (mapped_square (mapped_square hl)) i
    operator d z = f z ∧ Above F (f z) := by
  refine ⟨hz.compare (fun x hx y => ?_),Above.rotated _ _ _ hi hz⟩
  rw [matrix_entry]
  exact support_link hs hj hl hv hζ hi ha hx h y

theorem relation (hs : Transcendental k s) (hj : j^2 = 1) (hl : l^2 = 1) (he : j = -l)
    (hv : (aeval s P)^2 ≠ 4) (hζ : IsPrimitiveRoot ζ 5)
    (ha : Transcendental F a.x) (h : Incident ((algebraMap k L ζ)^(2:ℤ)) a b) :
    Relation s L (cycle a b) (cycle b a) := by
  let m := (algebraMap F L).comp (algebraMap k F)
  let g := algebraMap F L (aeval s P)
  have h₁ : m j ^ 2 = 1 := mapped_square (mapped_square hj)
  have h₂ : m l ^ 2 = 1 := mapped_square (mapped_square hl)
  have h₃ : m j = -m l := by rw [he,map_neg]
  have h₄ := hζ.map_of_injective (algebraMap k L).injective
  have h₅ : ¬ (5:ℤ) ∣ 2*2 := by decide
  have h₆ : ¬ (5:ℤ) ∣ 2*(-2) := by decide
  have hb := dominant h₁ h₂ (fifth_power h₄ 2) (distinct h₄ h₅) h ha
  have h' := (incident_reverse h₄ h₁ h₂ h₅ a b).mp h
  have d := rows hj hl hζ h₅ h
  have e := rows hl hj hζ h₆ h'
  have hg : g ≠ 2*m j := by
    intro eq
    apply hv
    apply (algebraMap F L).injective
    rw [map_pow,map_ofNat]
    change g^2 = 4
    rw [eq,mul_pow,h₁]
    norm_num
  let A := (operator e).comp (operator d)
  have H (z : FiberCycles P s L j) (hz : Above F z) :
      A z = gramMap h₄ h₁ h₂ g z ∧ Above F (A z) := by
    obtain ⟨h₇,h₈⟩ := on_generic hs hj hl hv hζ h₅ ha h d hz
    obtain ⟨h₉,h₁₀⟩ := on_generic hs hl hj hv hζ h₆ hb h' e h₈
    rw [show A z = _ from (congrArg (operator e) h₇).trans h₉]
    exact ⟨rfl,h₁₀⟩
  refine ⟨d,e,?_⟩
  intro z hz heq
  change Principal (A (A z) - 5 • A z + 5 • z)
  rw [(H _ (H z hz).2).1,(H z hz).1]
  exact divisor_polynomial h₄ h₁ h₂ h₃ hg heq

end Graph

end Twist

end

end TruthMines.OddTrace
