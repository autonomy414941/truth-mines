module

public import TruthMines.Results.StrictStability.TwoByTwo

/-!
Scalar elimination for the trace of an even product. The two
traceless generators satisfy quadratic relations. Keeping four traces
removes both the change of basis in Du's folding lemma and the square
roots in the alphabet. The recursion commutes with scalar extension.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Matrix

structure Four (F : Type) where
  e : F
  r : F
  s : F
  j : F

namespace Four

variable {F L : Type} [Field F] [Field L]

def left (c t x : F) (z : Four F) : Four F :=
  ⟨z.r + x*z.e, c*z.e + x*z.r, t*z.e - z.j + x*z.s, t*z.r - c*z.s + x*z.j⟩

def right (c x : F) (z : Four F) : Four F :=
  ⟨z.s + x*z.e, z.j + x*z.r, c*z.e + x*z.s, c*z.r + x*z.j⟩

def stretch (m : F) (z : Four F) : Four F :=
  ⟨m*z.e,m*z.r,m*z.s,m*z.j⟩

def map (f : F →+* L) (z : Four F) : Four L := ⟨f z.e,f z.r,f z.s,f z.j⟩

def calcTrace (m c t : F) : Word → Four F
  | a::b::w => stretch m <| left c t (spin a) <| right c (-spin b) <| calcTrace m c t w
  | _ => ⟨2,0,0,t⟩

theorem map_calc (f : F →+* L) (m c t : F) (w : Word) :
    (calcTrace m c t w).map f = calcTrace (f m) (f c) (f t) w := by
  induction w using calcTrace.induct with
  | case1 a b w ih =>
    rw [calcTrace,calcTrace,←ih]
    simp [map,stretch,left,right]
  | case2 w h => simp [calcTrace,map,show f 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

end Four

def observe (A B T : Mat₂) : Four ℂ :=
  ⟨T.trace, (A*T).trace, (B*T).trace, (A*(B*T)).trace⟩

structure Relations (A B : Mat₂) (c t : ℂ) : Prop where
  a0 : A.trace = 0
  b0 : B.trace = 0
  aa : A * A = c • (1 : Mat₂)
  bb : B * B = c • (1 : Mat₂)
  ab : A * B + B * A = t • (1 : Mat₂)
  tr : (A * B).trace = t

theorem traceless_sq (A : Mat₂) (h : A.trace = 0) : A * A = -A.det • (1 : Mat₂) := by
  rw [trace_fin_two,←eq_neg_iff_add_eq_zero] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,det_fin_two,h] <;> ring

theorem traceless_mul (A B : Mat₂) (h : A.trace = 0) (k : B.trace = 0) :
    A * B + B * A = (A * B).trace • (1 : Mat₂) := by
  rw [trace_fin_two,←eq_neg_iff_add_eq_zero] at h k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two,h,k] <;> ring

theorem observe_smul (A B T : Mat₂) (x : ℂ) :
    observe A B (x • T) = Four.stretch x (observe A B T) := by
  simp [observe,Four.stretch]

namespace Relations

variable {A B : Mat₂} {c t : ℂ} (h : Relations A B c t)
include h

theorem init : observe A B 1 = ⟨2,0,0,t⟩ := by
  simp [observe,h.a0,h.b0,h.tr]

theorem left (x : ℂ) (T : Mat₂) :
    observe A B ((A + x • (1:Mat₂)) * T) = Four.left c t x (observe A B T) := by
  have he : B * A = t • (1:Mat₂) - A * B := eq_sub_of_add_eq' h.ab
  have haa (X : Mat₂) : A * (A * X) = c • X := by rw [←mul_assoc,h.aa]; simp
  have hba (X : Mat₂) : B * (A * X) = t • X - A * (B * X) := by
    rw [←mul_assoc,he,sub_mul,mul_assoc]; simp
  simp [observe,Four.left,add_mul,mul_add,hba,haa,mul_sub]

theorem right (x : ℂ) (T : Mat₂) :
    observe A B ((B + x • (1:Mat₂)) * T) = Four.right c x (observe A B T) := by
  have hbb (X : Mat₂) : B * (B * X) = c • X := by rw [←mul_assoc,h.bb]; simp
  simp [observe,Four.right,add_mul,mul_add,hbb]

end Relations

/-- Pair the letters before changing scale. -/
def blocks (P : Bool → Bool → Mat₂) : Word → Mat₂
  | a::b::w => P a b * blocks P w
  | _ => 1

theorem Relations.blocks_trace {A B : Mat₂} {c t : ℂ} (h : Relations A B c t)
    (m : ℂ) (P : Bool → Bool → Mat₂)
    (hp : ∀ a b, P a b = m • ((A + (spin a:ℂ) • (1:Mat₂)) *
      (B + (-(spin b:ℂ)) • (1:Mat₂)))) (w : Word) :
    (blocks P w).trace = (Four.calcTrace m c t w).e := by
  suffices hh : observe A B (blocks P w) = Four.calcTrace m c t w from congrArg Four.e hh
  induction w using blocks.induct with
  | case1 a b w ih =>
    rw [blocks,hp,smul_mul_assoc,mul_assoc,observe_smul,h.left,h.right,ih,Four.calcTrace]
  | case2 w hw =>
    rw [blocks,Four.calcTrace]
    · exact h.init
    all_goals exact hw

end TruthMines.Results.StrictStability
