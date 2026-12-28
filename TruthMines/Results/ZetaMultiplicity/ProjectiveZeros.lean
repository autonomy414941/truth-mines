module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveDegree
public import TruthMines.Results.ZetaMultiplicity.CriticalOrders
public import TruthMines.Results.ZetaMultiplicity.SquareOrders
public import TruthMines.Results.ZetaMultiplicity.TernaryOrders

/-!
# Large orders for odd projective linear groups

The two certificates apply respectively when the split torus in PSL₂
contains an involution and when a nontrivial translation has order three.
They give both weighted lower proportions and separated critical zeros.
-/

@[expose] public noncomputable section

open Filter TruthMines.Core.NumberTheory ERH Artin
open scoped MatrixGroups

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PGL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ

/-- At the threshold q+1, the stronger lower bound 1/q applies for q = 1 mod 4. -/
theorem projective_square (hq : Fintype.card F % 4 = 1) {Z : ℂ → ℂ}
    (hZ : IsDedekindZeta M Z) :
    1 / (Fintype.card F : ℝ) ≤ liminf (proportion M (Fintype.card F + 1)) atTop ∧
      Frequent Z (Fintype.card F + 1) := by
  have hc := square_certificate ρ hρ hq
  have hp := Fintype.card_pos (α := F)
  exact ⟨hc.trans (certified_le _ _),frequent_of_certified _ hZ (lt_of_lt_of_le (by positivity) hc)⟩

/-- In characteristic three the tetrahedral comparison also works when q = 3 mod 4. -/
theorem projective_ternary [CharP F 3] (hq : 3 < Fintype.card F)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta M Z) :
    ((Fintype.card F : ℝ)-3) / (Fintype.card F * ((Fintype.card F : ℝ)-1)) ≤
      liminf (proportion M (Fintype.card F + 1)) atTop ∧ Frequent Z (Fintype.card F + 1) := by
  have hc := ternary_certificate ρ hρ
  have h₃ : (3:ℝ) < Fintype.card F := by exact_mod_cast hq
  have h₁ : (1:ℝ) < Fintype.card F := lt_trans (by norm_num) h₃
  refine ⟨hc.trans (certified_le _ _),frequent_of_certified _ hZ (lt_of_lt_of_le ?_ hc)⟩
  exact div_pos (sub_pos.mpr h₃) (mul_pos (zero_lt_one.trans h₁) (sub_pos.mpr h₁))

omit hρ in
private theorem lower_threshold {Z : ℂ → ℂ} {m n : ℕ} (hm : m ≤ n) (h : Frequent Z n) :
    Frequent Z m := by
  have hh {z : ℂ} (hz : CriticalZero Z n z) : CriticalZero Z m z :=
    ⟨hz.1,hz.2.1,le_trans (by exact_mod_cast hm) hz.2.2⟩
  obtain ⟨⟨c,hc,he⟩,⟨A,b,hA,hb,hs⟩⟩ := h
  refine ⟨⟨c,hc,?_⟩,⟨A,b,hA,hb,?_⟩⟩
  · filter_upwards [he] with T ht
    obtain ⟨S,hS,hsp,hz⟩ := ht
    exact ⟨S,hS,hsp,fun z hz' => ⟨(hz z hz').1,hh (hz z hz').2⟩⟩
  · filter_upwards [hs] with t ht
    obtain ⟨S,hz,hS⟩ := ht
    exact ⟨S,fun z hz' => ⟨(hz z hz').1,hh (hz z hz').2⟩,hS⟩

/-- The order bound applies to each irreducible degree, including the maximum. -/
theorem frequent_irreducible [TopologicalSpace PGL(2,F)] [DiscreteTopology PGL(2,F)]
    (hq : 3 < Fintype.card F) (hf : Fintype.card F % 4 = 1 ∨ ringChar F = 3)
    (i : Irr ℂ PGL(2,F)) {Z : ℂ → ℂ} (hZ : IsDedekindZeta M Z) : Frequent Z i.rep.dim := by
  rcases hf with he|he
  · exact lower_threshold (degree_le (by omega) i) (projective_square ρ hρ he hZ).2
  · let : CharP F 3 := by rw [← he]; infer_instance
    exact lower_threshold (degree_le ternary_odd i) (projective_ternary ρ hρ hq hZ).2

end TruthMines.ZetaMultiplicity.Odd
