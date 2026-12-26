module

public import TruthMines.Results.LacunarySeries.Realization.Monomials

/-!
# Independence of the two exponents in the residue field

Divide any polynomial evaluated at `M,k` by its leading monomial.
The limit is the nonzero leading coefficient, so the residue cannot
vanish. A linear change of variables gives independence of `M,N`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods

variable {b : ℕ} {c : Finset ι → ℕ} {ν : ℕ → ι}
variable {A : Coding b c ν} {i : ι} {s : Scale}

open MvPolynomial

private theorem subtract {R : Type} [CommRing R] [Algebra ℂ R] {x y : R}
    (h : AlgebraicIndependent ℂ (pair x y)) :
    AlgebraicIndependent ℂ (pair x (x-y)) := by
  let f : Bool → MvPolynomial Bool ℂ := pair (X true) (X true - X false)
  have he : (fun j => aeval (pair x y) (f j)) = pair x (x-y) := by
    funext j
    cases j <;> simp [f,pair]
  have hi : (bind₁ f).comp (bind₁ f) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    cases j <;> simp [f,pair]
  refine algebraicIndependent_iff.mpr fun p hp => ?_
  have hz : bind₁ f p = 0 := (algebraicIndependent_iff.mp h _) (by
    rw [aeval_bind₁,he,hp])
  exact (DFunLike.congr_fun hi p).symm.trans (by rw [AlgHom.comp_apply,hz,map_zero])

namespace Sample

variable (h : Sample A i s)
include h

theorem slow_power (m : Powers) : Slow s (A.power m) :=
  (h.slow_M.pow _).mul (h.slow_k.pow _)

theorem slow_eval (p : MvPolynomial Bool ℂ) : Slow s (A.evaluate p) :=
  s.slowAlgebra.sum_mem fun m _ => (slow_const _ _).mul (h.slow_power m)

theorem red_evaluate (p : MvPolynomial Bool ℂ) :
    s.red (A.evaluate p) = aeval
      (pair (s.red fun n => (A.M n : ℂ)) (s.red fun n => (A.k n : ℂ))) p := by
  unfold Coding.evaluate
  rw [Scale.red_sum p.support (fun m => (slow_const _ _).mul (h.slow_power m))]
  conv_rhs => rw [p.as_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Scale.red_mul (slow_const s _) (h.slow_power m), Scale.red_const,
    aeval_monomial,Finsupp.prod_pow,Fintype.prod_bool]
  rw [show A.power m = (fun n => (A.M n : ℂ)) ^ m true * (fun n => (A.k n : ℂ)) ^ m false
    from rfl, Scale.red_mul (h.slow_M.pow _) (h.slow_k.pow _),
    Scale.red_pow h.slow_M,Scale.red_pow h.slow_k]
  rfl

theorem independent_shift : AlgebraicIndependent ℂ
    (pair (s.red fun n => (A.M n : ℂ)) (s.red fun n => (A.k n : ℂ))) := by
  refine algebraicIndependent_iff.mpr fun p hp => ?_
  by_contra hn
  obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image p.support rank (support_nonempty.mpr hn)
  have hs : Slow s (A.power l)⁻¹ := by
    refine slow_of_bounded (C := 1) (.of_forall fun n => ?_)
    rw [Pi.inv_apply,norm_inv]
    exact inv_le_one_of_one_le₀ (A.power_ge l n)
  have hz : s.red (A.evaluate p * (A.power l)⁻¹) = 0 := by
    rw [Scale.red_mul (h.slow_eval p) hs,h.red_evaluate,hp,zero_mul]
  exact (mem_support_iff.mp hl) (Scale.limit_of_red_zero ((h.slow_eval p).mul hs)
    ((A.leading p hl hmax).mono_left h.top) hz)

theorem independent_exponents : AlgebraicIndependent ℂ
    (pair (s.red fun n => (A.M n : ℂ)) (s.red fun n => (A.N n : ℂ))) := by
  have he : (fun n => (A.M n : ℂ)) - (fun n => (A.k n : ℂ)) =
      (fun n => (A.N n : ℂ)) := by
    funext n
    simp [A.pair]
  have hh := subtract h.independent_shift
  rwa [← Scale.red_sub h.slow_M h.slow_k,he] at hh

end Sample

end TruthMines.LacunarySeries.Realization
