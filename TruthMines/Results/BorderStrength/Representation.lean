module

public import TruthMines.Results.BorderStrength.Quartic
public import TruthMines.Results.BorderStrength.Polar

/-! Convert a strength decomposition into a symmetric bilinear map after
imposing the linear factors. -/

@[expose] public section

open Finset MvPolynomial
  TruthMines.Core.Algebra.PolynomialStrength
  TruthMines.Core.Algebra.PolynomialStrength.Quartic

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {V K : Type} [Field K] [CharZero K]

theorem bilinear {P : MvPolynomial V K} (h : P.IsHomogeneous 2) :
    ∃ B : (V → K) →ₗ[K] (V → K) →ₗ[K] K,
      (∀ x y, B x y = B y x) ∧ ∀ x, B x x = eval x P := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp,by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨B,hB,eB⟩ := h₁
    obtain ⟨D,hD,eD⟩ := h₂
    exact ⟨B+D,fun x y => congrArg₂ (· + ·) (hB x y) (hD x y),by simp [eB,eD]⟩
  | monomial d c hc =>
    have hd : d.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hc
    obtain ⟨j,a,rfl,ha⟩ := peel d hd
    obtain ⟨i,b,rfl,hb⟩ := peel a ha
    rw [(Finsupp.degree_eq_zero_iff b).mp hb,monomial_add_single,monomial_add_single,
      monomial_zero',pow_one,pow_one]
    let B : (V → K) →ₗ[K] (V → K) →ₗ[K] K := LinearMap.mk₂ K
      (fun x y => c / 2 * (x i * y j + x j * y i))
      (by intros; simp only [Pi.add_apply]; ring)
      (by intros; simp only [Pi.smul_apply,smul_eq_mul]; ring)
      (by intros; simp only [Pi.add_apply]; ring)
      (by intros; simp only [Pi.smul_apply,smul_eq_mul]; ring)
    refine ⟨B,fun x y => ?_,fun x => ?_⟩
    · simp only [B,LinearMap.mk₂_apply]
      ring
    simp only [B,LinearMap.mk₂_apply,map_mul,eval_C,eval_X]
    ring

theorem representation {P : MvPolynomial V K} {s : ℕ} (h : Splits P s) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
        (L : (V → K) →ₗ[K] (A → K)) (F : Map₂ K (V → K) B),
      Fintype.card A + Fintype.card B ≤ s ∧ (∀ x y, F x y = F y x) ∧
      ∀ v, L v = 0 → norm F v = 2 * eval v P := by
  obtain ⟨A,B,hA,hB,l,c,Q,R,hc,hl,hq,hP⟩ := h
  choose L hL using fun i => eval_one (hl i).1
  choose q sq eq using fun i => bilinear (hq i).1
  choose r sr er using fun i => bilinear (hq i).2
  let F : Map₂ K (V → K) B := LinearMap.mk₂ K
    (fun x y => (fun i => q i x y,fun i => r i x y))
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
  refine ⟨A,B,hA,hB,LinearMap.pi L,F,hc,?_,?_⟩
  · intro x y
    exact Prod.ext (funext fun i => sq i x y) (funext fun i => sr i x y)
  intro v hv
  have hz (i) : eval v (l i) = 0 := (hL i v).symm.trans (congrFun hv i)
  rw [hP,map_add,map_sum,map_sum,sum_eq_zero (s := univ) (f := fun i => eval v (l i * c i))
    (by simp [hz]),zero_add,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change q i v v * r i v v + r i v v * q i v v = _
  rw [eq,er,map_mul]
  ring

end
end TruthMines.Results.BorderStrength
