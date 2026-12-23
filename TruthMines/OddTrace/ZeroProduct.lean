module

public import TruthMines.OddTrace.Quintic

/-!
# The full divisor of the degree-five pencil

There is exactly one extra zero at the fixed branch point, common to
the two sections of any ratio. All ideal products are computed in the
full affine coordinate ring.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

open Polynomial Branch Cover
open scoped Function

variable {k : Type*} [Field k] {g σ ζ : k}

def abscissas (v : Fin 5 → Surface g σ) : Option (Fin 5) → k
  | none => -(2*σ)
  | some i => (v i).x

def zeros (v : Fin 5 → Surface g σ) : Option (Fin 5) → Ideal (Coord g σ)
  | none => fixed g σ
  | some i => ideal (v i)

theorem distinct_x (v : Fin 5 → Surface g σ) (hv : Function.Injective (fun i => (v i).x)) :
    Function.Injective (abscissas v) := by
  have hn (i) : (v i).x ≠ -(2*σ) := by
    intro he
    exact offset_ne (v i) (by rw [he,neg_add_cancel])
  rintro (_|i) (_|j) h
  · rfl
  · exact False.elim (hn j h.symm)
  · exact False.elim (hn i h)
  · exact congrArg some (hv h)

theorem distinct_zeros (v : Fin 5 → Surface g σ) (hv : Function.Injective v) :
    Pairwise (IsCoprime on zeros v) := by
  rintro (_|i) (_|j) h
  · exact False.elim (h rfl)
  · exact fixed_coprime _
  · exact (fixed_coprime _).symm
  · exact coprime (hv.ne (fun h' => h (congrArg some h')))

variable [CharZero k] (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1)

theorem zeros_mem (a : Cover g) (i : Option (Fin 5)) (f : Coord g σ) :
    f ∈ zeros (vertex h hs a) i ↔
    (substY (cubic σ (plane (project hs a))) f).eval (abscissas (vertex h hs a) i) = 0 := by
  cases i with
  | none =>
    change atBranch g σ f = 0 ↔ _ = 0
    simp [abscissas,atBranch_formula,substY,cubic_eval,factor]
  | some j =>
    let v := vertex h hs a j
    have hv : (plane (project hs a))*factor σ v.x = v.y := by
      rw [← vertex_plane h hs a j]
      exact div_mul_cancel₀ _ (factor_ne hs v)
    change eval v f = 0 ↔ (substY (cubic σ (plane (project hs a))) f).eval v.x = 0
    rw [eval_formula,substY,eval_add,eval_mul,cubic_eval,hv]

theorem pentagon_product (hg : g ≠ 2*σ) (a : Cover g) :
    fixed g σ * ∏ i, ideal (vertex h hs a i) =
      principal (line g σ (cubic σ (plane (project hs a)))) := by
  have hv := distinct_x _ (xs_injective h hs a)
  have hu : 1-plane (project hs a)^2 ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (plane_ne hs hg _))
  have he := section_product _ hv _ _ (distinct_zeros _ (vertex_injective h hs a))
    (zeros_mem h hs a) hu
  rw [Fintype.prod_option,Fintype.prod_option] at he
  exact he (by rw [norm_factor hs,xs_product h hs hg];rfl)

end Divisors

end Twist

end

end TruthMines.OddTrace
