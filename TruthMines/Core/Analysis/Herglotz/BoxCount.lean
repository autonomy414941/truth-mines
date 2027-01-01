module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.NatAbs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Overlap counts for lattice boxes

The normalized Fejér mass of a fixed lattice displacement is the
product of its one-dimensional overlap fractions. The overlap
fractions tend to one on growing boxes.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped BigOperators Topology
noncomputable section

namespace TruthMines.Core.Analysis.Herglotz

variable {d : Type*} [Fintype d] [DecidableEq d]

private abbrev AxisPair (N : ℕ) (k : ℤ) :=
  {p : Fin N × Fin N // (p.2.val : ℤ) - (p.1.val : ℤ) = k}

private def axisPairNatEquiv (N k : ℕ) : Fin (N-k) ≃ AxisPair N (k:ℤ) where
  toFun a := ⟨(⟨a.val, by have := a.isLt; omega⟩,
      ⟨a.val+k, by have := a.isLt; omega⟩), by push_cast; ring⟩
  invFun p := ⟨p.val.1.val, by
    have h := p.property
    have hv := p.val.2.isLt
    omega⟩
  left_inv a := Fin.ext rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext rfl
    · apply Fin.ext
      have h := p.property
      change p.val.1.val+k=p.val.2.val
      omega

private def axisPairNegEquiv (N : ℕ) (k : ℤ) : AxisPair N k ≃ AxisPair N (-k) where
  toFun p := ⟨(p.val.2,p.val.1), by have h := p.property; dsimp; omega⟩
  invFun p := ⟨(p.val.2,p.val.1), by have h := p.property; dsimp; omega⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext rfl

private theorem axisPair_card (N : ℕ) (k : ℤ) :
    Fintype.card (AxisPair N k) = N-k.natAbs := by
  by_cases hk : 0 ≤ k
  · calc
      _ = Fintype.card (AxisPair N (k.natAbs:ℤ)) := by rw [Int.natAbs_of_nonneg hk]
      _ = N-k.natAbs := by simpa using (Fintype.card_congr (axisPairNatEquiv N k.natAbs)).symm
  · have hnk : 0 ≤ -k := by omega
    calc
      _ = Fintype.card (AxisPair N (-k)) := Fintype.card_congr (axisPairNegEquiv N k)
      _ = Fintype.card (AxisPair N ((-k).natAbs:ℤ)) := by rw [Int.natAbs_of_nonneg hnk]
      _ = N-(-k).natAbs := by simpa using (Fintype.card_congr (axisPairNatEquiv N (-k).natAbs)).symm
      _ = _ := by rw [Int.natAbs_neg]

private abbrev Box (d : Type*) (N : ℕ) := d → Fin N

private def boxPoint {N : ℕ} (x : Box d N) : d → ℤ := fun j ↦ (x j).val

private abbrev BoxPair (d : Type*) (N : ℕ) (k : d → ℤ) :=
  {p : Box d N × Box d N // boxPoint p.2 - boxPoint p.1 = k}

private def boxPairEquiv (N : ℕ) (k : d → ℤ) :
    BoxPair d N k ≃ ((j : d) → AxisPair N (k j)) where
  toFun p j := ⟨(p.val.1 j,p.val.2 j),congrFun p.property j⟩
  invFun q := ⟨(fun j ↦ (q j).val.1, fun j ↦ (q j).val.2), funext (fun j ↦ (q j).property)⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

private theorem boxPair_card (N : ℕ) (k : d → ℤ) :
    Fintype.card (BoxPair d N k) = ∏ j, (N-(k j).natAbs) := by
  classical
  rw [Fintype.card_congr (boxPairEquiv N k), Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ ↦ axisPair_card N (k j)

private theorem boxPair_sum {R : Type*} [Semiring R] (N : ℕ) (k : d → ℤ) (a : R) :
    (∑ x : Box d N, ∑ y : Box d N, if boxPoint y-boxPoint x=k then a else 0) =
      ((∏ j, (N-(k j).natAbs) : ℕ) : R)*a := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← boxPair_card N k]
  rw [← Finset.sum_filter]
  simp [Fintype.card_subtype]

private def boxOverlap (N : ℕ) (k : d → ℤ) : ℝ :=
  (∏ j, (N-(k j).natAbs) : ℕ) / (Fintype.card (Box d N) : ℝ)

private theorem boxOverlap_zero (N : ℕ) (hN : 0 < N) :
    boxOverlap N (0 : d → ℤ) = 1 := by
  classical
  have hcard : 0 < Fintype.card (Box d N) := Fintype.card_pos_iff.mpr ⟨fun _ ↦ ⟨0,hN⟩⟩
  unfold boxOverlap
  rw [show (∏ j : d, (N-((0 : d → ℤ) j).natAbs))=Fintype.card (Box d N) by
    simp [Box,Fintype.card_pi]]
  exact div_self (by exact_mod_cast hcard.ne')

private theorem boxOverlap_tendsto_one (k : d → ℤ) :
    Tendsto (fun n : ℕ ↦ boxOverlap (n+1) k) atTop (𝓝 1) := by
  classical
  have hi (j : d) : Tendsto (fun n : ℕ ↦ ((n+1-(k j).natAbs : ℕ) : ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((k j).natAbs : ℝ))
    simp only [mul_zero] at hh
    have hl : Tendsto (fun n : ℕ ↦ 1-((k j).natAbs : ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hh
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (k j).natAbs] with n hn
    rw [Nat.cast_sub (by omega : (k j).natAbs ≤ n+1)]
    push_cast
    field_simp
  have hh := tendsto_finsetProd Finset.univ (fun j _ ↦ hi j)
  simp only [Finset.prod_const_one] at hh
  apply hh.congr
  intro n
  unfold boxOverlap
  push_cast
  rw [Finset.prod_div_distrib]
  simp [Box,Fintype.card_pi, Nat.cast_add]

end TruthMines.Core.Analysis.Herglotz
