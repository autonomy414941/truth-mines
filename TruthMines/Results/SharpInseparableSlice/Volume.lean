/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.TailCoupling
public import TruthMines.Results.SharpInseparableSlice.Statement
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! A genuine Lebesgue-volume comparison for the finite digit counts.
Homothetic inner and outer sandwiches replace any appeal to an
unformalized Riemann-sum approximation or boundary regularity. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Volume

open Finset Set MeasureTheory Module TailCoupling Filter Topology
open scoped Pointwise Classical ENNReal

noncomputable section

def tail (d r : ℕ) : Set (Fin r→ℝ) :=
  {x | (∀ i,x i∈Set.Icc 0 1) ∧ (∑ i,x i) ≤ (r:ℝ)/(d:ℝ)}

theorem tail_finite (d r : ℕ) : volume (tail d r) ≠ ∞ := by
  have h : tail d r ⊆ Set.Icc (0 : Fin r→ℝ) 1 := by
    intro x hx
    exact ⟨fun i => (hx.1 i).1,fun i => (hx.1 i).2⟩
  have hle := measure_mono (μ:=volume) h
  have hc : volume (Set.Icc (0 : Fin r→ℝ) 1) < ∞ := by simp [Real.volume_Icc_pi]
  exact ne_of_lt (hle.trans_lt hc)

theorem tail_pos {d r : ℕ} (hd : 0<d) : 0<tailVolume d r := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h : Set.Icc (0 : Fin r→ℝ) (fun _ => (d:ℝ)⁻¹) ⊆ tail d r := by
    intro x hx
    refine ⟨fun i => ⟨hx.1 i,(hx.2 i).trans ?_⟩,?_⟩
    · exact inv_le_one_of_one_le₀ hd1
    · calc
        (∑ i,x i) ≤ ∑ _ : Fin r,(d:ℝ)⁻¹ := sum_le_sum fun i _ => hx.2 i
        _ = (r:ℝ)/(d:ℝ) := by simp [div_eq_mul_inv,nsmul_eq_mul]
  have hle := measure_mono (μ:=volume) h
  have hpos : 0<volume (Set.Icc (0 : Fin r→ℝ) (fun _ => (d:ℝ)⁻¹)) := by
    rw [Real.volume_Icc_pi]
    rw [pos_iff_ne_zero,Finset.prod_ne_zero_iff]
    intro i _
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by simp [hd']))
  change 0 < (volume (tail d r)).toReal
  exact ENNReal.toReal_pos (ne_of_gt (hpos.trans_le hle)) (tail_finite d r)

def cell {d r M : ℕ} (m : Low d r M) : Set (Fin r→ℝ) :=
  Set.pi univ (fun j => Ico
    (((m.val j).val:ℝ)/(M+1 : ℝ))
    ((((m.val j).val:ℝ)+1)/(M+1 : ℝ)))

def grid (d r M : ℕ) : Set (Fin r→ℝ) := ⋃ m : Low d r M, cell m

theorem cell_measurable {d r M : ℕ} (m : Low d r M) : MeasurableSet (cell m) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)

theorem cell_disjoint {d r M : ℕ} :
    Pairwise (fun m n : Low d r M => Disjoint (cell m) (cell n)) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro x hx hy
  apply hmn
  apply Subtype.ext
  funext j
  apply Fin.ext
  have hm := hx j (mem_univ j)
  have hn := hy j (mem_univ j)
  have hq : (0:ℝ)<M+1 := by positivity
  change ((m.val j).val:ℝ)/(M+1:ℝ) ≤ x j ∧
    x j < (((m.val j).val:ℝ)+1)/(M+1:ℝ) at hm
  change ((n.val j).val:ℝ)/(M+1:ℝ) ≤ x j ∧
    x j < (((n.val j).val:ℝ)+1)/(M+1:ℝ) at hn
  have h₁ := (div_le_iff₀ hq).mp hm.1
  have h₂ := (lt_div_iff₀ hq).mp hm.2
  have h₃ := (div_le_iff₀ hq).mp hn.1
  have h₄ := (lt_div_iff₀ hq).mp hn.2
  have hmn' : ((m.val j).val:ℝ) < ((n.val j).val:ℝ)+1 := h₁.trans_lt h₄
  have hnm' : ((n.val j).val:ℝ) < ((m.val j).val:ℝ)+1 := h₃.trans_lt h₂
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast hmn'))
    (Nat.lt_succ_iff.mp (by exact_mod_cast hnm'))

theorem cell_volume {d r M : ℕ} (m : Low d r M) :
    volume (cell m)=ENNReal.ofReal (((M+1:ℝ)⁻¹)^r) := by
  unfold cell
  rw [Real.volume_pi_Ico]
  have he (j : Fin r) : (((m.val j).val:ℝ)+1)/(M+1:ℝ) -
      ((m.val j).val:ℝ)/(M+1:ℝ)=(M+1:ℝ)⁻¹ := by field_simp; ring
  simp only [he,prod_const,card_univ,Fintype.card_fin,ENNReal.ofReal_pow (by positivity : 0≤(M+1:ℝ)⁻¹)]

theorem grid_volume (d r M : ℕ) :
    (volume (grid d r M)).toReal =
      (Fintype.card (Low d r M) : ℝ)/((M+1:ℝ)^r) := by
  unfold grid
  rw [measure_iUnion cell_disjoint cell_measurable,tsum_fintype]
  simp_rw [cell_volume]
  rw [sum_const,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)]
  simp [div_eq_mul_inv,inv_pow]

private theorem grid_finite (d r M : ℕ) : volume (grid d r M) ≠∞ := by
  unfold grid
  rw [measure_iUnion cell_disjoint cell_measurable,tsum_fintype]
  simp only [cell_volume,sum_const,card_univ,nsmul_eq_mul]
  exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top

private theorem scale_volume {d r : ℕ} {c : ℝ} (hc : 0≤ c) :
    (volume (c • tail d r)).toReal = c^r * tailVolume d r := by
  rw [Measure.addHaar_smul_of_nonneg volume hc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc _),finrank_pi,Fintype.card_fin]
  rfl

private theorem scale_finite {d r : ℕ} {c : ℝ} (hc : 0≤ c) :
    volume (c • tail d r) ≠ ∞ := by
  rw [Measure.addHaar_smul_of_nonneg volume hc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tail_finite _ _)

theorem inner_subset {d r M : ℕ} (hd : 0<d) :
    ((M:ℝ)/(M+1:ℝ)) • tail d r ⊆ grid d r M := by
  classical
  rintro _ ⟨x,hx,rfl⟩
  let lam := (M:ℝ)/(M+1:ℝ)
  let y : Fin r→ℝ := lam • x
  have hq : (0:ℝ)<M+1 := by positivity
  have hlam : 0≤ lam := by positivity
  have hlam' : lam<1 := (div_lt_iff₀ hq).mpr (by linarith)
  have hy (j : Fin r) : 0≤ y j ∧ y j<1 := by
    change 0≤ lam*x j ∧ lam*x j<1
    exact ⟨mul_nonneg hlam (hx.1 j).1,
      (mul_le_of_le_one_right hlam (hx.1 j).2).trans_lt hlam'⟩
  let a (j : Fin r) := ⌊(M+1:ℝ)*y j⌋₊
  have ha (j : Fin r) : a j<M+1 := by
    apply (Nat.floor_lt (mul_nonneg hq.le (hy j).1)).2
    simpa only [Nat.cast_succ] using (mul_lt_of_lt_one_right hq (hy j).2)
  have hs : d*(∑ j, a j)≤ r*M := by
    have he : (∑ j,(a j:ℝ))≤(M+1:ℝ)*(∑ j,y j) := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => Nat.floor_le (mul_nonneg hq.le (hy j).1)
    have hySum : (∑ j,y j)=lam*(∑ j,x j) := by simp [y,Pi.smul_apply,smul_eq_mul,mul_sum]
    have hlamq : (M+1:ℝ)*lam=M := by dsimp [lam]; field_simp
    rw [hySum,← mul_assoc,hlamq] at he
    have hd' : 0<(d:ℝ) := by exact_mod_cast hd
    have hsum := (le_div_iff₀ hd').mp hx.2
    have hm : (d:ℝ)*(∑ j,(a j:ℝ))≤(r:ℝ)*(M:ℝ) := by
      calc
        (d:ℝ)*(∑ j,(a j:ℝ)) ≤ (d:ℝ)*((M:ℝ)*(∑ j,x j)) :=
          mul_le_mul_of_nonneg_left he hd'.le
        _ = (M:ℝ)*((∑ j,x j)*(d:ℝ)) := by ring
        _ ≤ (M:ℝ)*r := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = (r:ℝ)*M := mul_comm _ _
    exact_mod_cast hm
  let m : Low d r M := ⟨fun j => ⟨a j,ha j⟩,hs⟩
  apply mem_iUnion.mpr
  refine ⟨m,fun j _ => ?_⟩
  change (a j:ℝ)/(M+1:ℝ)≤ y j ∧ y j<((a j:ℝ)+1)/(M+1:ℝ)
  constructor
  · rw [div_le_iff₀ hq,mul_comm]
    exact Nat.floor_le (mul_nonneg hq.le (hy j).1)
  · rw [lt_div_iff₀ hq,mul_comm]
    exact Nat.lt_floor_add_one _

theorem outer_subset {d r M : ℕ} (hd : 0<d) :
    grid d r M ⊆ (((M:ℝ)+d)/(M+1:ℝ)) • tail d r := by
  classical
  intro x hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  let γ := ((M:ℝ)+d)/(M+1:ℝ)
  have hq : 0<(M+1:ℝ) := by positivity
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hγ : 0<γ := div_pos (by positivity) hq
  have hγ' : 1≤γ := (le_div_iff₀ hq).mpr (by
    have h : (1:ℝ)≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith)
  let y : Fin r→ℝ := γ⁻¹ • x
  have hx' (j : Fin r) : 0≤ x j ∧ x j≤1 := by
    have hh := hm j (mem_univ j)
    change ((m.val j).val:ℝ)/(M+1:ℝ)≤ x j ∧
      x j<(((m.val j).val:ℝ)+1)/(M+1:ℝ) at hh
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hq.le).trans hh.1,hh.2.le.trans ?_⟩
    rw [div_le_iff₀ hq]
    have h : ((m.val j).val:ℝ)≤ M := by exact_mod_cast Nat.lt_succ_iff.mp (m.val j).isLt
    linarith
  have hs : (∑ j,x j) ≤ γ * ((r:ℝ)/(d:ℝ)) := by
    have he : (∑ j,x j)*(M+1:ℝ) ≤ (∑ j,((m.val j).val:ℝ)) + r := by
      rw [sum_mul,show (r:ℝ)=∑ _ : Fin r,(1:ℝ) by simp,← sum_add_distrib]
      exact sum_le_sum fun j _ => ((lt_div_iff₀ hq).mp (hm j (mem_univ j)).2).le
    have ht : (d:ℝ)*(∑ j,((m.val j).val:ℝ))≤(r:ℝ)*M := by exact_mod_cast m.prop
    have he' := mul_le_mul_of_nonneg_left he hd'.le
    have hprod : (∑ j,x j)*(M+1:ℝ)*(d:ℝ) ≤ (r:ℝ)*((M:ℝ)+d) := by nlinarith
    dsimp [γ]
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos hq hd')]
    nlinarith
  refine ⟨y,⟨fun j => ?_,?_⟩,?_⟩
  · change 0≤γ⁻¹*x j ∧ γ⁻¹*x j≤1
    refine ⟨mul_nonneg (inv_nonneg.mpr hγ.le) (hx' j).1,?_⟩
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hγ.le) (hx' j).2).trans
      (inv_le_one_of_one_le₀ hγ')
  · simp only [y,Pi.smul_apply,smul_eq_mul,← mul_sum]
    rw [← div_eq_inv_mul,div_le_iff₀ hγ]
    simpa [mul_comm] using hs
  · change γ • (γ⁻¹ • x)=x
    simp [smul_smul,hγ.ne']

def fraction (d r M : ℕ) : ℝ :=
  (Fintype.card (Low d r M) : ℝ)/((M+1:ℝ)^r)

/-- Explicit two-sided finite-mesh comparison, including dimension zero. -/
theorem fraction_bounds {d r M : ℕ} (hd : 0<d) :
    ((M:ℝ)/(M+1:ℝ))^r * tailVolume d r ≤ fraction d r M ∧
    fraction d r M ≤ (((M:ℝ)+d)/(M+1:ℝ))^r * tailVolume d r := by
  constructor
  · have h := ENNReal.toReal_mono (grid_finite d r M)
      (measure_mono (μ:=volume) (inner_subset (r:=r) (M:=M) hd))
    rw [scale_volume (by positivity),grid_volume] at h
    exact h
  · have h := ENNReal.toReal_mono (scale_finite (d:=d) (r:=r) (c:=((M:ℝ)+d)/(M+1:ℝ))
      (by positivity)) (measure_mono (μ:=volume) (outer_subset (r:=r) (M:=M) hd))
    rw [scale_volume (by positivity),grid_volume] at h
    exact h

/-- The grid fraction tends to the actual lower-tail Lebesgue measure. -/
theorem fraction_tendsto {d r : ℕ} (hd : 0<d) :
    Tendsto (fraction d r) atTop (𝓝 (tailVolume d r)) := by
  have hN : Tendsto (fun n : ℕ => ((n:ℝ)+1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hInv := tendsto_inv_atTop_zero.comp hN
  have hInner : Tendsto (fun n : ℕ => (n:ℝ)/(n+1:ℝ)) atTop (𝓝 1) := by
    have he : (fun n : ℕ => (n:ℝ)/(n+1:ℝ)) = fun n : ℕ => 1-((n:ℝ)+1)⁻¹ := by
      funext n; field_simp; ring
    rw [he]
    simpa using tendsto_const_nhds.sub hInv
  have hOuter : Tendsto (fun n : ℕ => ((n:ℝ)+d)/(n+1:ℝ)) atTop (𝓝 1) := by
    have he : (fun n : ℕ => ((n:ℝ)+d)/(n+1:ℝ)) =
        fun n : ℕ => 1+((d:ℝ)-1)*((n:ℝ)+1)⁻¹ := by
      funext n; field_simp; ring
    rw [he]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hInv)
  have hL := (hInner.pow r).mul_const (tailVolume d r)
  have hU := (hOuter.pow r).mul_const (tailVolume d r)
  simp only [one_pow,one_mul] at hL hU
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU
    (fun M => (fraction_bounds hd (M:=M) (r:=r)).1)
    (fun M => (fraction_bounds hd (M:=M) (r:=r)).2)

end
end TruthMines.Results.SharpInseparableSlice.Volume
