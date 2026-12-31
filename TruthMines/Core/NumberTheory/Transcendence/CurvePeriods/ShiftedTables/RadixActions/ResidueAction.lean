module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ResidueFamily

/-!
# Multiplication on boxes of rational residues

An action carries a degree cost on the ordinary generators and a step
size on the residues. Its error can be taken below the sampling precision
by the amount needed to pay for growth of the ordinary generators.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling)

open Submodule

variable [Sampling] {F : IntermediateField ℚ ℂ} {ι κ : Type}
    {x : ι → ℕ → ℚ} {y : κ → ℕ → ℚ} {u z : ℕ → ℂ}
    {C D H w W : ℝ} {R : ResidueFamily C} {S : ResidueFamily D} {m k d l : ℕ}

def Acts (F : IntermediateField ℚ ℂ) (x : ι → ℕ → ℚ) (R : ResidueFamily C)
    (w : ℝ) (d l : ℕ) (z : ℕ → ℂ) : Prop :=
  ∀ m, R.span F m * (F ∙ z) ≤
    level F x d * R.span F (m + l) ⊔ (growth (-w)).restrictScalars F

theorem level_one (F : IntermediateField ℚ ℂ) (x : ι → ℕ → ℚ) (d : ℕ) :
    (1 : ℕ → ℂ) ∈ level F x d := by
  apply level_mono (Nat.zero_le d)
  apply pow_le_level
  rw [pow_zero]
  exact one_le.mp le_rfl

namespace Acts

theorem of_basis (h : ∀ m i, complexify (R.v m i) * z ∈
    level F x d * R.span F (m + l) ⊔ (growth (-w)).restrictScalars F) :
    Acts F x R w d l z := by
  intro m
  rw [ResidueFamily.span, span_mul_span, span_le]
  rintro _ ⟨_, ⟨i,rfl⟩, _, rfl, rfl⟩
  exact h m i

theorem apply (h : Acts F x R w d l z) (hu : u ∈ R.span F m) :
    u * z ∈ level F x d * R.span F (m + l) ⊔ (growth (-w)).restrictScalars F :=
  h m (mul_mem_mul hu (mem_span_singleton_self _))

theorem mono (h : Acts F x R W d l z) (hxy : Set.range x ⊆ Set.range y)
    (hw : w ≤ W) {d' l' : ℕ} (hd : d ≤ d') (hl : l ≤ l') :
    Acts F y R w d' l' z := fun m => (h m).trans
  (sup_le_sup (mul_le_mul' ((level_mono_coords hxy).trans (level_mono hd))
    (R.span_mono (Nat.add_le_add_left hl _))) (restrictScalars_mono F (growth.mono (neg_le_neg hw))))

theorem stride (h : Acts F x R w d l z) : Acts F x (R.stride l) w d 1 z := by
  intro m
  change R.span F (m*l) * _ ≤ level F x d * R.span F ((m+1)*l) ⊔ _
  rw [Nat.succ_mul]
  exact h _

theorem level (h : z ∈ RadixActions.level F x d) : Acts F x R w d l z := by
  apply of_basis
  intro m i
  rw [mul_comm _ z]
  exact (le_sup_left : _ ≤ _ ⊔ (growth (-w)).restrictScalars F)
    (mul_mem_mul h (R.span_mono (Nat.le_add_right m l) (R.mem F m i)))

theorem approx (h : Acts F x R w d l z) (hu : u - z ∈ growth (-w)) :
    Acts F x R w d l u := by
  apply of_basis
  intro m i
  rw [← sub_add_cancel u z, mul_add]
  have hh : complexify (R.v m i) * (u-z) ∈ growth (-w) := by
    simpa only [zero_add] using growth.mul (R.bounded m i) hu
  exact Submodule.add_mem _ (le_sup_right (a := RadixActions.level F x d * R.span F (m+l))
    (b := (growth (-w)).restrictScalars F) hh) (h.apply (R.mem F m i))

theorem add (h : Acts F x R w d l z) (g : Acts F x R w d l u) :
    Acts F x R w d l (z+u) := by
  apply of_basis
  intro m i
  rw [mul_add]
  exact Submodule.add_mem _ (h.apply (R.mem F m i)) (g.apply (R.mem F m i))

theorem extend (h : Acts F x R W d l z)
    (hg : generators F x ≤ (growth H).restrictScalars F) (hw : w + k * H ≤ W)
    (hu : u ∈ RadixActions.level F x k * R.span F m) :
    u * z ∈ RadixActions.level F x (k+d) * R.span F (m+l) ⊔
      (growth (-w)).restrictScalars F := by
  have hh := mul_le_mul' (le_refl (RadixActions.level F x k)) (h m)
  rw [← mul_assoc, Submodule.mul_sup, ← mul_assoc] at hh
  apply (hh.trans (sup_le_sup (mul_le_mul' level_mul le_rfl) ?_))
    (mul_mem_mul hu (mem_span_singleton_self _))
  exact (growth_mul_le (level_growth hg k) (le_refl ((growth (-W)).restrictScalars F))).trans
    (restrictScalars_mono F (growth.mono (by linarith)))

/-- When the second factor is small it also improves the precision
of the approximation to the first factor. -/
theorem mul {d' l' : ℕ} {a V : ℝ} (h : Acts F x R V d l z) (g : Acts F x R W d' l' u)
    (hu : u ∈ growth a) (hg : generators F x ≤ (growth H).restrictScalars F)
    (hw : w + d * H ≤ W) (hw' : w + a ≤ V) :
    Acts F x R w (d+d') (l+l') (z*u) := by
  apply of_basis
  intro m i
  obtain ⟨v,hv,t,ht,he⟩ := mem_sup.mp (h.apply (R.mem F m i))
  rw [← mul_assoc, ← he, add_mul, ← Nat.add_assoc]
  have hh : t * u ∈ growth (-w) := growth.mono (by linarith : -V + a ≤ -w)
    (growth.mul (show t ∈ growth (-V) from ht) hu)
  exact Submodule.add_mem _ (g.extend hg hw hv)
    ((le_sup_right : (growth (-w)).restrictScalars F ≤ _ ⊔ _) hh)

theorem left (h : Acts F x R w d l z) (S : ResidueFamily D) :
    Acts F x (R.prod S) w d l z := by
  intro m
  rw [ResidueFamily.span_prod, ResidueFamily.span_prod, mul_right_comm, ← mul_assoc]
  refine (mul_le_mul' (h m) le_rfl).trans ?_
  rw [Submodule.sup_mul]
  refine sup_le_sup (mul_le_mul' le_rfl (S.span_mono (Nat.le_add_right m l))) ?_
  simpa only [add_zero] using growth_mul_le (le_refl ((growth (-w)).restrictScalars F))
    (S.span_growth (m := m))

theorem right (h : Acts F x S w d l z) (R : ResidueFamily C) :
    Acts F x (R.prod S) w d l z := by
  intro m
  simpa only [ResidueFamily.span_prod, mul_comm (R.span F m), mul_comm (R.span F (m+l))]
    using h.left R m

end Acts
end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
