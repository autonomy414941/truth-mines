module

public import TruthMines.Results.SharpBias.Grid
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Independent monomials on each fiber, separated by the
characteristic functions of the individual ground-field points. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset Submodule Module MvPolynomial
noncomputable section

variable {K X Q : Type} [Field K] [Fintype X] [Fintype Q]

abbrev Points (K : Type) (n : X → ℕ) := Σ x, Fin (n x) → K
abbrev Words (n : X → ℕ) (k : ℕ) :=
  Σ x, ↥((univ : Finset (Fin (n x))).finsuppAntidiag k)

def coord {n : X → ℕ} (g : ∀ x, (Fin (n x) → K) →ₗ[K] (Q → K)) (j : Q)
    (w : Points K n) : K := g w.1 w.2 j

variable [DecidableEq X]

def mark (K : Type) [Field K] (n : X → ℕ) (x : X) (w : Points K n) : K :=
  if w.1 = x then 1 else 0

def recover {n : X → ℕ} (g : ∀ x, (Fin (n x) → K) →ₗ[K] (Q → K))
    (h : ∀ x, (Q → K) →ₗ[K] (Fin (n x) → K))
    (x : X) (i : Fin (n x)) (w : Points K n) : K := h x (g w.1 w.2) i

variable {n : X → ℕ} (g : ∀ x, (Fin (n x) → K) →ₗ[K] (Q → K))
    (h : ∀ x, (Q → K) →ₗ[K] (Fin (n x) → K))

omit [Fintype X] [DecidableEq X] in
theorem recover_mem (x : X) (i : Fin (n x)) : recover g h x i ∈ lin K (coord g) := by
  let B := Pi.basisFun K Q
  have he : recover g h x i = ∑ j, h x (B j) i • coord g j := by
    funext w
    have H := congrArg (fun u => h x u i) (B.sum_repr (g w.1 w.2))
    simpa [B, recover, coord, sum_apply, mul_comm] using H.symm
  rw [he]
  exact sum_mem fun j _ => smul_mem _ _ (lin_mem _ j)

def candidates {k : ℕ} (a : Words n k) : Points K n → K :=
  mark K n a.1 * (∏ i, (recover g h a.1 i) ^ a.2.val i)

omit [Fintype Q] in
theorem candidates_indep [Infinite K] (hh : ∀ x, h x ∘ₗ g x = LinearMap.id)
    (k : ℕ) : LinearIndependent K (candidates g h (k := k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rintro ⟨x,d⟩
  let p : MvPolynomial (Fin (n x)) K :=
    ∑ d : ↥((univ : Finset (Fin (n x))).finsuppAntidiag k), monomial d.val (c ⟨x,d⟩)
  have hp : p = 0 := by
    apply MvPolynomial.funext
    intro u
    have hz := congrFun hc (⟨x,u⟩ : Points K n)
    have h₀ : h x (g x u) = u := DFunLike.congr_fun (hh x) u
    rw [Fintype.sum_sigma, sum_apply, sum_eq_single x] at hz
    · have hprod : ∀ a : Fin (n x) →₀ ℕ, (a.prod fun i b => u i ^ b) = ∏ i, u i ^ a i :=
        fun a => Finsupp.prod_fintype a _ (by simp)
      simpa [p, candidates, mark, recover, h₀, sum_apply, prod_apply,
        eval_monomial, hprod] using hz
    · intro z _ hne
      simp [sum_apply, candidates, mark, Ne.symm hne]
    · simp
  have he := congrArg (fun r : MvPolynomial (Fin (n x)) K => r.coeff d.val) hp
  simpa [p, coeff_sum, coeff_monomial, Subtype.val_inj] using he

theorem fiber_bound [Infinite K] {W B : Submodule K (Points K n → K)}
    [Module.Finite K B] (hg : ∀ x, Function.Injective (g x)) (k : ℕ) (hwb : W ≤ B)
    (hu : lin K (coord g) ^ k ≤ W) (hm : ∀ x, mark K n x ∈ acts W) :
    ∑ x, (n x + k - 1).choose k ≤ finrank K B := by
  choose h hh using fun x =>
    LinearMap.exists_leftInverse_of_injective (g x) (LinearMap.ker_eq_bot.mpr (hg x))
  have hm' : ∀ a : Words n k, candidates g h a ∈ B := by
    intro a
    apply hwb
    apply hm a.1
    apply hu
    have hp := scale_prod (lin K (coord g)) (recover_mem g h a.1) a.2.val
    rwa [(mem_finsuppAntidiag.mp a.2.property).1] at hp
  let v : Words n k → B := fun a => ⟨_, hm' a⟩
  have hv : LinearIndependent K v :=
    LinearIndependent.of_comp B.subtype (candidates_indep g h hh k)
  simpa [Words, Fintype.card_sigma, card_finsuppAntidiag_nat_eq_choose]
    using hv.fintype_card_le_finrank

end
end TruthMines.Results.SharpBias
