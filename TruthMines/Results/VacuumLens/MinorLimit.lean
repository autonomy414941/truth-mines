module

public import TruthMines.Results.VacuumLens.Principal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Every two by two minor has at most the original pole order
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology

/-- Finite after multiplying by the local pole weight. -/
@[expose] def Controlled (h a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, Tendsto (fun x => weight h a x * f x) (𝓝[≠] a) (𝓝 c)

variable {F G : ℝ → Mat} {A B : Side} {h a b : ℝ} {s : Finset ℝ}

theorem Controlled.neg {f : ℝ → ℝ} (hf : Controlled h a f) :
    Controlled h a (fun x => -f x) := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨-c,by simpa [mul_neg] using hc.neg⟩

theorem Expansion.opposite (p : Expansion s h b G)
    (ha : h-a ∈ s) (i j : Fin 3) : Controlled h a (fun x => G (h-x) i j) := by
  have ht := (p.leading ha i j).comp (reflect h a)
  by_cases he : h=0 ∧ a=0
  · obtain ⟨rfl,rfl⟩ := he
    refine ⟨_,ht.congr' ?_⟩
    refine Eventually.of_forall fun x => ?_
    simp [Function.comp,weight]
  have he' : ¬(h=0 ∧ h-a=0) := by
    rintro ⟨rfl,ha⟩
    exact he ⟨rfl,by simpa using ha⟩
  refine ⟨_,ht.neg.congr' ?_⟩
  refine Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply,weight,he,he',↓reduceIte]
  ring

private noncomputable def fromInverse (F : Mat) : Mat :=
  !![F 0 0, F 0 2, -F 0 1; F 2 0, F 2 2, -F 2 1; -F 1 0, -F 1 2, F 1 1]

private theorem reverse_pair {F G : Mat} (hd : F.det = -1)
    (hi : toInverse G = -F.adjugate) : G.adjugate = -fromInverse F := by
  have hp : F * toInverse G = 1 := by
    rw [hi,mul_neg,Matrix.mul_adjugate,hd]
    simp
  have hh := congrArg Matrix.det hp
  rw [Matrix.det_mul,hd,Matrix.det_one,neg_one_mul] at hh
  have hd' : (toInverse G).det = -1 := by linarith
  have he : F * (toInverse G * (toInverse G).adjugate) = (toInverse G).adjugate := by
    rw [← Matrix.mul_assoc,hp,Matrix.one_mul]
  rw [Matrix.mul_adjugate,hd'] at he
  have hv : -F = (toInverse G).adjugate := by simpa using he
  have hx : -fromInverse F = fromInverse (-F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hx,hv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fromInverse,toInverse,Matrix.adjugate_fin_three] <;> ring

@[expose] def MinorOrder (s : Finset ℝ) (h : ℝ) (F : ℝ → Mat) : Prop :=
  ∀ a ∈ s, ∀ i j, Controlled h a (fun x => (F x).adjugate i j)

namespace Rods.System
variable {e : Rods} {u v : ℝ}

theorem left_order {α γ : ℝ} (p : e.System F G u v α γ)
    (q : Expansion (e.B.poles e.h e.A) e.h b G) : MinorOrder (e.A.poles e.h e.B) e.h F := by
  intro a ha i j
  have hs := q.opposite (Side.flip.mpr ha)
  have hn : Controlled e.h a (fun x => -(toInverse (G (e.h-x)) i j)) := by
    fin_cases i <;> fin_cases j <;> simp [toInverse] <;> first | exact (hs _ _).neg | exact hs _ _
  obtain ⟨c,hc⟩ := hn
  refine ⟨c,hc.congr' ?_⟩
  filter_upwards [avoid_near (e.A.poles e.h e.B) a] with x hx
  simp only [(p.matrices x hx).2,Matrix.neg_apply,neg_neg]

theorem right_order {α γ : ℝ} (p : e.System F G u v α γ)
    (q : Expansion (e.A.poles e.h e.B) e.h b F) : MinorOrder (e.B.poles e.h e.A) e.h G := by
  intro a ha i j
  have hs := q.opposite (Side.flip.mpr ha)
  have hn : Controlled e.h a (fun x => -(fromInverse (F (e.h-x)) i j)) := by
    fin_cases i <;> fin_cases j <;> simp [fromInverse] <;> first | exact (hs _ _).neg | exact hs _ _
  obtain ⟨c,hc⟩ := hn
  refine ⟨c,hc.congr' ?_⟩
  filter_upwards [avoid_near (e.B.poles e.h e.A) a] with x hx
  have hm := p.matrices _ (mt Side.flip.mp hx)
  rw [sub_sub_cancel] at hm
  simp only [reverse_pair hm.1 hm.2,Matrix.neg_apply]

end Rods.System

/-- Two by two minor with a diagonal pivot k. -/
@[expose] def pivot (i j k : Fin 3) (M : Mat) :=
  M i j*M k k - M i k*M k j

private theorem pivot_eq (i j k : Fin 3) (M : Mat) :
    pivot i j k M = if i=k ∨ j=k then 0 else
      (if i=j then 1 else -1) * M.adjugate (-(j+k)) (-(i+k)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [pivot, Matrix.adjugate_fin_three] <;> ring

theorem MinorOrder.pivot_order (p : MinorOrder s h F) (ha : a ∈ s) (i j k : Fin 3) :
    Controlled h a (fun x => pivot i j k (F x)) := by
  simp only [pivot_eq]
  by_cases he : i=k ∨ j=k
  · simp only [he,↓reduceIte]
    exact ⟨0,by simp⟩
  simp only [he,↓reduceIte]
  obtain ⟨c,hc⟩ := p a ha (-(j+k)) (-(i+k))
  refine ⟨_,(hc.const_mul (if i=j then 1 else -1)).congr' ?_⟩
  exact Eventually.of_forall fun x => by ring

end TruthMines.Results.VacuumLens
