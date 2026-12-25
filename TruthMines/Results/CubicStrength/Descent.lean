module

public import TruthMines.Results.CubicStrength.Equations
public import TruthMines.Core.Algebra.TensorStrength
public import TruthMines.Core.FieldTheory.InseparableGeneration

@[expose] public section

/-! A diagonal version of slice descent. All three inputs use the same lift
so one need only know vanishing of the cubic on the chosen subspace. -/

open Finset Module MvPolynomial IntermediateField
open TruthMines.Core.Algebra.TensorStrength TruthMines.Core.FieldTheory.InseparableGeneration

namespace TruthMines.Results.CubicStrength

noncomputable section

variable {ι : Type} [Fintype ι] {K E : Type} [Field K] [Field E] [Algebra K E]

theorem represent {P : MvPolynomial ι K} (h : P.IsHomogeneous 3) : ∃ T, cubic T = P := by
  classical
  refine cubic_induction (q := fun F => ∃ T, cubic T = F) h ?_ ?_ ?_
  · exact ⟨0, by simp [cubic]⟩
  · rintro _ _ ⟨T,rfl⟩ ⟨S,rfl⟩
    exact ⟨T+S, by simp [cubic, add_mul, sum_add_distrib]⟩
  · intro c i j k
    refine ⟨fun a b d => if a = i then if b = j then if d = k then c else 0 else 0 else 0,?_⟩
    simp [cubic, apply_ite, ite_mul, mul_assoc]

def ZeroOn (T : Table ι K) (U : Submodule K (ι → K)) : Prop :=
  ∀ x ∈ U, form T x x x = 0

theorem down [FiniteDimensional K E] (P : PowerBasis K E) (T : Table ι K)
    (U : Submodule E (ι → E)) (h : ZeroOn (changeField T) U) :
    ∃ V, ZeroOn T V ∧ codim V ≤ 3 * codim U := by
  let m := (P.dim+2)/3
  have hd0 := finrank_pos (R := K) (M := E)
  rw [P.finrank] at hd0
  have hm : 0 < m := by unfold m; omega
  have hd : finrank K E ≤ 3*m := by rw [P.finrank]; unfold m; omega
  have hh : 3*(m-1) < P.dim := by unfold m; omega
  obtain ⟨j,V,hc,hv⟩ := lift_space P.gen hm hd U
  refine ⟨V,?_,hc⟩
  intro x hx
  obtain ⟨q,hq,rfl,hj⟩ := hv x hx
  exact top_term P hh T q q q j j j hj hj hj (h _ hq)

theorem descend_cubic [Algebra.IsAlgebraic K E] (T : Table ι K) (U : Submodule E (ι → E))
    (h : ZeroOn (changeField T) U) (l : List E)
    (hs : entries U ⊆ (adjoin K {x | x ∈ l} : Set E)) :
    ∃ V, ZeroOn T V ∧ codim V ≤ 3^l.length * codim U := by
  induction l generalizing K with
  | nil =>
    have hh : adjoin K {x : E | x ∈ ([] : List E)} = ⊥ := by simp
    rw [hh] at hs
    obtain ⟨V,hc,hv⟩ := descend (K := K) U hs
    refine ⟨V,?_,by simp [hc]⟩
    intro x hx
    apply (algebraMap K E).injective
    rw [← extend_form, map_zero]
    exact h _ (hv x hx)
  | cons a l ih =>
    let L := K⟮a⟯
    have ha := (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
    let : FiniteDimensional K L := adjoin.finiteDimensional ha
    let : Algebra.IsAlgebraic L E :=
      ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).tower_top L⟩
    have he : (changeField (changeField T : Table ι L) : Table ι E) = changeField T := by
      funext i j k
      exact (IsScalarTower.algebraMap_apply K L E _).symm
    rw [← he] at h
    have hb : adjoin K {x | x ∈ a :: l} ≤ (adjoin L {x | x ∈ l}).restrictScalars K :=
      adjoin_cons_le_restrictScalars K a l
    obtain ⟨V,hv,hc⟩ := ih (changeField T : Table ι L) h (fun x hx => hb (hs hx))
    obtain ⟨W,hw,hd⟩ := down (adjoin.powerBasis ha) T V hv
    refine ⟨W,hw,hd.trans ?_⟩
    rw [List.length_cons, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left 3 hc

theorem comparison {p : ℕ} [Fact p.Prime] [CharP K p] (hp : 3 < p) (b : List K)
    (hb : Generates p b) {P : MvPolynomial ι K} (h : P.IsHomogeneous 3) :
    strength P ≤ 3^(b.length+1) * strength (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P) := by
  obtain ⟨T,rfl⟩ := represent h
  let E := AlgebraicClosure K
  rw [map_cubic]
  obtain ⟨U,hc,hu⟩ := equations hp (homogeneous (changeField T : Table ι E))
  obtain ⟨l,hl,hs⟩ := generators b hb (entries U) (Set.finite_range _)
  have he : ZeroOn (changeField T) U := fun x hx => (eval_cubic _ _).symm.trans (hu x hx)
  obtain ⟨V,hv,hb'⟩ := descend_cubic T U he l hs
  exact (strength_le hp h V (fun x hx => (eval_cubic _ _).trans (hv x hx))).trans
    (hb'.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hl) hc))

end
end TruthMines.Results.CubicStrength
