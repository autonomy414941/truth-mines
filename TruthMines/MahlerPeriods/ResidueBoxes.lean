module

public import TruthMines.MahlerPeriods.ResidueCarry

/-!
# Products of residue shifts

Index the residues by a box of multiplicities of the selected positions.
Multiplication by any one selected shift increases the side by just one,
up to small parameters and an arbitrarily small error. The common height
bound is independent of the side of this box.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Finset

variable {B : Finset Radix} {ι κ : Type} [Fintype κ] {f : κ → Positions} {m l : ℕ}

def total (f : κ → Positions) (a : Box κ m) : Positions :=
  ∑ j, (a j).val • f j

@[simp] theorem total_zero (f : κ → Positions) (m : ℕ) : total f (0 : Box κ m) = 0 := by
  simp [total]

private theorem total_inc (f : κ → Positions) (a : Box κ m) (i : κ) :
    ∃ b : Box κ (m + 1), total f b = total f a + f i := by
  classical
  let b : Box κ (m + 1) := fun j =>
    ⟨(a j).val + if j = i then 1 else 0, by have := (a j).isLt; split <;> omega⟩
  refine ⟨b, ?_⟩
  simp [total, b, add_smul, sum_add_distrib, ite_smul]

def residueSpan (B : Finset Radix) (f : κ → Positions) (m : ℕ) : Submodule qbar (ℕ → ℂ) :=
  Submodule.span qbar (Set.range fun a : Box κ m => complexify (residue B (total f a)))

theorem mem_residueSpan (B : Finset Radix) (f : κ → Positions) (a : Box κ m) :
    complexify (residue B (total f a)) ∈ residueSpan B f m :=
  Submodule.subset_span (Set.mem_range_self _)

theorem residueSpan_mono (h : m ≤ l) : residueSpan B f m ≤ residueSpan B f l := by
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨fun j => ⟨(a j).val, (a j).isLt.trans_le (Nat.succ_le_succ h)⟩, rfl⟩

variable [Sampling] {x : ι → ℕ → ℚ}

theorem residueSpan_growth : residueSpan B f m ≤ (growth 0).restrictScalars qbar := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact residue_growth _ _

theorem carry_span (h : ∀ b ∈ B, complexify b.clock ∈ parameters x) (w : ℝ) :
    residueSpan B f m * shiftSpan B f ≤
      level x 0 * residueSpan B f (m + 1) ⊔ (growth (-w)).restrictScalars qbar := by
  rw [residueSpan, shiftSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
  obtain ⟨z, hz, he⟩ := carry h (total f a) (f i) w
  obtain ⟨b, hb⟩ := total_inc f a i
  rw [← hb] at he
  apply Submodule.mem_sup.mpr
  exact ⟨_, Submodule.mul_mem_mul hz (mem_residueSpan B f b), _, he, add_sub_cancel ..⟩

variable {H : ℝ} {k d : ℕ}

theorem product_growth (hx : generators x ≤ (growth H).restrictScalars qbar) :
    level x k * residueSpan B f m ≤ (growth (k * H)).restrictScalars qbar := by
  simpa only [add_zero] using growth_mul_le (level_growth hx k)
    (residueSpan_growth (B := B) (f := f) (m := m))

theorem multiply_shift (hx : generators x ≤ (growth H).restrictScalars qbar)
    (h : ∀ b ∈ B, complexify b.clock ∈ parameters x) (w : ℝ) :
    (level x k * residueSpan B f m) * (level x d * shiftSpan B f) ≤
      level x (k + d) * residueSpan B f (m + 1) ⊔ (growth (-w)).restrictScalars qbar := by
  rw [mul_mul_mul_comm]
  apply (mul_le_mul' level_mul (carry_span h (w + ((k + d : ℕ) : ℝ) * H))).trans
  rw [Submodule.mul_sup, ← mul_assoc]
  refine sup_le_sup (mul_le_mul' ?_ le_rfl) ?_
  · simpa only [add_zero] using level_mul (x := x) (k := k + d) (l := 0)
  · have hh := growth_mul_le (level_growth hx (k + d))
      (le_refl ((growth (-(w + ((k + d : ℕ) : ℝ) * H))).restrictScalars qbar))
    rwa [show ((k + d : ℕ) : ℝ) * H + -(w + ((k + d : ℕ) : ℝ) * H) = -w by ring] at hh

end TruthMines.MahlerPeriods
