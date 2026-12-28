module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrdersArithmetic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Soundness of the reflected arithmetic. -/

@[expose] public section

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

def cOps : Ops ℂ := ⟨GaussianInt.toComplex,(·+·),Neg.neg,(·*·)⟩

def denseEval (x : ℂ) : Dense → ℂ
  | [] => 0
  | a::s => (a : ℂ) + x*denseEval x s

private lemma eval_dadd (x : ℂ) (s t : Dense) :
    denseEval x (dadd s t) = denseEval x s + denseEval x t := by
  induction s generalizing t with
  | nil => simp [dadd, denseEval]
  | cons a s ih =>
    cases t with
    | nil => simp [dadd,denseEval]
    | cons b t => simp [dadd,denseEval,ih,GaussianInt.toComplex_add]; ring

private lemma eval_scale (x : ℂ) (a : G) (s : Dense) :
    denseEval x (s.map (a*·)) = (a : ℂ) * denseEval x s := by
  induction s with
  | nil => simp [denseEval]
  | cons b s ih => simp [denseEval, ih, GaussianInt.toComplex_mul]; ring

private lemma eval_dmul (x : ℂ) : ∀ (s t : Dense),
    denseEval x (dmul s t) = denseEval x s * denseEval x t
  | [],t => by simp [dmul,denseEval]
  | [a],t => by simp [dmul,denseEval,eval_scale]
  | a::b::s,t => by
    rw [dmul,eval_dadd,eval_scale,denseEval,eval_dmul x (b::s) t]
    simp only [denseEval, GaussianInt.toComplex_zero, zero_add]
    ring

private lemma eval_neg (x : ℂ) (s : Dense) : denseEval x (s.map Neg.neg) = -denseEval x s := by
  induction s with
  | nil => simp [denseEval]
  | cons a s ih => simp [denseEval, ih, GaussianInt.toComplex_neg]; ring

structure OpsHom {V W : Type*} (a : Ops V) (b : Ops W) (f : V → W) : Prop where
  cn (g) : f (a.c g) = b.c g
  ad (x y) : f (a.add x y) = b.add (f x) (f y)
  ng (x) : f (a.neg x) = b.neg (f x)
  ml (x y) : f (a.mul x y) = b.mul (f x) (f y)

private theorem OpsHom.pow {V W : Type*} {a : Ops V} {b : Ops W} {f : V → W}
    (h : OpsHom a b f) (x : V) (n : ℕ) : f (power a x n) = power b (f x) n := by
  induction n with
  | zero => exact h.cn _
  | succ n ih => simp only [power, h.ml, ih]

private theorem OpsHom.jets {V W : Type*} {a : Ops V} {b : Ops W} {f : V → W}
    (h : OpsHom a b f) (l : List (V×V)) :
    (f (jet a l).1,f (jet a l).2) = jet b (l.map fun v => (f v.1,f v.2)) := by
  induction l with
  | nil => simp [jet,h.cn]
  | cons v l ih =>
    cases v
    simp only [List.map_cons,jet,h.ml,h.ad]
    rw [← ih]

lemma OpsHom.clear_eq {V W : Type*} {a : Ops V} {b : Ops W} {f : V → W}
    (h : OpsHom a b f) (p : Code) (q : V) (t₀ t₁ : G) :
    f (clear a p q t₀ t₁) = clear b p (f q) t₀ t₁ := by
  have h₁ (l : List (V×V)) := congrArg Prod.fst (h.jets l)
  have h₂ (l : List (V×V)) := congrArg Prod.snd (h.jets l)
  dsimp only at h₁ h₂
  simp +contextual [clear,h.cn,h.ml,h.ng,h.ad,h.pow,h₁,h₂,List.map_map,Function.comp_def,
    apply_ite]

theorem dense_hom (x : ℂ) : OpsHom dOps cOps (denseEval x) where
  cn g := by simp [dOps,cOps,denseEval]
  ad := eval_dadd x
  ng := eval_neg x
  ml := eval_dmul x

theorem integer_hom : OpsHom gOps cOps GaussianInt.toComplex where
  cn _ := rfl
  ad := GaussianInt.toComplex.map_add
  ng := GaussianInt.toComplex.map_neg
  ml := GaussianInt.toComplex.map_mul

theorem reflected_nonneg (x : ℝ) (hx : 0 ≤ x) (s : Dense)
    (hs : s.all (fun v => decide (0 ≤ v.re)) = true) :
    0 ≤ (denseEval (x : ℂ) s).re := by
  induction s with
  | nil => simp [denseEval]
  | cons a s ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    have ha : 0 ≤ (a : ℂ).re := by rw [← GaussianInt.intCast_re]; exact_mod_cast hs.1
    simpa [denseEval] using add_nonneg ha (mul_nonneg hx (ih hs.2))

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
