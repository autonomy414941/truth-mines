module

public import TruthMines.Results.ZetaMultiplicity.RelativeOrders
public import TruthMines.Core.NumberTheory.Arith.Artin.Decompose
public import TruthMines.Core.NumberTheory.Arith.Artin.Line
import TruthMines.Core.NumberTheory.Arith.Artin.ScalarAction

/-!
# The local Heilbronn character

For the finite Galois extension L/K, weight each irreducible character
by the order of its Artin L-function. These integers may have either
sign. Frobenius reciprocity shows that restriction to the subgroup
corresponding to an intermediate field agrees with the analogous
construction over that field.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {K E L : IntermediateField ℚ ℂ} [NumberField K] [NumberField E] [NumberField L]

variable (K L) in
omit [NumberField K] in
abbrev spectrum := (perm qbar (isOpen_GKrel (K := K) (L := L))).constituents

omit [NumberField K] in
theorem mem_spectrum [(GKrel K L).Normal] (i : Irr qbar (GK K)) :
    i ∈ spectrum K L ↔ GKrel K L ≤ i.rep.ρ.ker :=
  mem_constituents_perm isOpen_GKrel i

omit [NumberField K] in
theorem contains [(GKrel K L).Normal] {A : Artin qbar (GK K)} (ha : GKrel K L ≤ A.ρ.ker) :
    A.constituents ⊆ spectrum K L := by
  intro i hi
  rw [mem_spectrum]
  exact (stable_ker (GKrel K L)).of_mult_pos ha ((A.mem_constituents i).mp hi)

variable [ComplexTheory]

variable (K L) in
def theta (s : ℂ) (g : GK K) : qbar :=
  ∑ i ∈ spectrum K L, (i.rep.ordL ∅ s : qbar) * i.character g

section
variable [Reciprocity] [Thesis.LTheory.{0}]

theorem order_sum [(GKrel K L).Normal] (e : K ≤ L) (s : ℂ) :
    zetaOrder L s = ∑ i ∈ spectrum K L, (i.rep.dim : ℤ) * i.rep.ordL ∅ s := by
  rw [← order_perm e, (isAdditive_ordL ∅ s).decomp _ (spectrum K L) (Finset.Subset.refl _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mult, pair_comm, pair_perm_of_le_ker _ _ ((mem_spectrum _).mp hi), nsmul_eq_mul]

end

theorem restriction [(GKrel K L).Normal] [(GKrel E L).Normal] (e : K ≤ E) (l : E ≤ L)
    (s : ℂ) (g : GK E) :
    theta K L s (inclusion_GK e g) = theta E L s g := by
  have hr (i : Irr qbar (GK K)) (hi : i ∈ spectrum K L) :
      i.character (inclusion_GK e g) =
        ∑ j ∈ spectrum E L, (((i.rep.res e).mult j : ℕ) : qbar) * j.character g := by
    have hk : GKrel E L ≤ (i.rep.res e).ρ.ker := by
      intro x hx
      exact (mem_spectrum (K := K) (L := L) i).mp hi
        (show inclusion_GK e x ∈ GKrel K L from hx)
    rw [← i.character_rep, ← character_res _ e, character_decomp _ _ (contains hk)]
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
  have ho (j : Irr qbar (GK E)) (hj : j ∈ spectrum E L) :
      (j.rep.ordL ∅ s : qbar) = ∑ i ∈ spectrum K L, (i.rep.ordL ∅ s : qbar) *
        ((i.rep.res e).mult j : qbar) := by
    have hk := j.rep.le_ker_ind e l ((mem_spectrum _).mp hj)
    have he := (isAdditive_ordL (K := K) ∅ s).decomp _ _ (contains hk)
    rw [ordL_ind, show overPlaces (inc e) ∅ = ∅ by ext; simp] at he
    rw [he, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mult, pair_comm, pair_ind_left, mult, mul_comm]
  unfold theta
  calc
    _ = ∑ i ∈ spectrum K L, ∑ j ∈ spectrum E L, (i.rep.ordL ∅ s : qbar) *
        ((i.rep.res e).mult j : qbar) * j.character g := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hr i hi, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ho j hj, Finset.sum_mul]

end TruthMines.ZetaMultiplicity.Heilbronn
