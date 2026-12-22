module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.FiniteRate
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι]

private noncomputable def iter (A : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | n + 1 => A + ((1 / 12 : ℝ) • (iter A n * iter A n))

private theorem iter_nonneg (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (n : ℕ) (i j : ι), 0 ≤ iter A n i j := by
  intro n
  induction n with
  | zero => intro i j; exact le_rfl
  | succ n hn =>
    intro i j
    change 0 ≤ A i j + (1 / 12 : ℝ) * (iter A n * iter A n) i j
    refine add_nonneg (hA i j) (mul_nonneg (by norm_num) ?_)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hn i z) (hn z j)

private theorem iter_mono (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (i j : ι) :
    Monotone (fun n : ℕ => iter A n i j) := by
  have h : ∀ (n : ℕ) (i j : ι), iter A n i j ≤ iter A (n + 1) i j := by
    intro n
    induction n with
    | zero => intro x y; exact iter_nonneg A hA 1 x y
    | succ n hn =>
      intro x y
      change A x y + (1 / 12 : ℝ) * (iter A n * iter A n) x y ≤
        A x y + (1 / 12 : ℝ) * (iter A (n + 1) * iter A (n + 1)) x y
      have hc : 0 ≤ (1 / 12 : ℝ) := by norm_num
      refine add_le_add (le_refl (A x y)) (mul_le_mul_of_nonneg_left ?_ hc)
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_le_sum fun z _ =>
        mul_le_mul (hn x z) (hn z y) (iter_nonneg A hA n z y) (iter_nonneg A hA (n + 1) x z)
  exact monotone_nat_of_le_succ fun n => h n i j

private theorem iter_symm (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j = A j i) :
    ∀ (n : ℕ) (i j : ι), iter A n i j = iter A n j i := by
  intro n
  induction n with
  | zero => intro i j; rfl
  | succ n hn =>
    intro i j
    change A i j + (1 / 12 : ℝ) * (iter A n * iter A n) i j =
      A j i + (1 / 12 : ℝ) * (iter A n * iter A n) j i
    rw [hA i j]
    refine congrArg (fun u : ℝ => A j i + (1 / 12 : ℝ) * u) ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [hn i z, hn z j, mul_comm]

private theorem iter_rows (A : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 3) :
    ∀ (n : ℕ) (i : ι), ∑ j, iter A n i j ≤ 6 := by
  intro n
  induction n with
  | zero => intro i; simp [iter]
  | succ n hn =>
    intro i
    let S := iter A n
    have hsq : ∑ j, (S * S) i j ≤ 36 := by
      calc
        _ = ∑ z, S i z * (∑ j, S z j) := by
          simp only [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_comm
        _ ≤ ∑ z, S i z * 6 := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hn z) (iter_nonneg A hA n i z)
        _ = (∑ z, S i z) * 6 := by rw [Finset.sum_mul]
        _ ≤ 36 := by dsimp [S]; linarith [hn i]
    change ∑ j, (A i j + (1 / 12 : ℝ) * (S * S) i j) ≤ 6
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hrow i, hsq]

theorem bounded_kernel_majorant (A : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hSym : ∀ i j, A i j = A j i)
    (hRow : ∀ i, ∑ j, A i j ≤ 3) :
    ∃ K : Matrix ι ι ℝ,
      (∀ i j, A i j ≤ K i j ∧ K i j = K j i) ∧
      (∀ i, ∑ j, K i j ≤ 6) ∧
      (∀ i j, A i j + (1 / 12 : ℝ) * (∑ z, K i z * K z j) ≤ K i j) := by
  let K : Matrix ι ι ℝ := fun i j => ⨆ n : ℕ, iter A n i j
  have hbdd (i j : ι) : BddAbove (Set.range (fun n : ℕ => iter A n i j)) := by
    refine ⟨6, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (Finset.single_le_sum (fun z _ => iter_nonneg A hA n i z)
      (Finset.mem_univ j)).trans (iter_rows A hA hRow n i)
  have hK (i j : ι) : Tendsto (fun n : ℕ => iter A n i j) atTop (𝓝 (K i j)) :=
    tendsto_atTop_ciSup (iter_mono A hA i j) (hbdd i j)
  have hsup (n : ℕ) (i j : ι) : iter A n i j ≤ K i j := le_ciSup (hbdd i j) n
  refine ⟨K, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨?_, ?_⟩
    · simpa [iter] using hsup 1 i j
    · change (⨆ n : ℕ, iter A n i j) = ⨆ n : ℕ, iter A n j i
      exact congrArg iSup (funext fun n => iter_symm A hSym n i j)
  · intro i
    have ht : Tendsto (fun n : ℕ => ∑ j, iter A n i j) atTop (𝓝 (∑ j, K i j)) :=
      tendsto_finsetSum _ fun j _ => hK i j
    exact le_of_tendsto ht (Eventually.of_forall fun n => iter_rows A hA hRow n i)
  · intro i j
    have ht : Tendsto (fun n : ℕ => ∑ z, iter A n i z * iter A n z j) atTop
        (𝓝 (∑ z, K i z * K z j)) :=
      tendsto_finsetSum _ fun z _ => (hK i z).mul (hK z j)
    have hh : Tendsto (fun n : ℕ => A i j + (1 / 12 : ℝ) *
        (∑ z, iter A n i z * iter A n z j)) atTop
        (𝓝 (A i j + (1 / 12 : ℝ) * (∑ z, K i z * K z j))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul ht)
    refine le_of_tendsto hh (Eventually.of_forall fun n => ?_)
    simpa only [iter, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply] using hsup (n + 1) i j

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private noncomputable def graphSeed (G : SimpleGraph ι) [DecidableRel G.Adj]
    (D : ℝ) : Matrix ι ι ℝ :=
  fun i j => (if i = j then (1 : ℝ) else 0) +
    (if G.Adj i j then D⁻¹ else 0) + (Fintype.card ι : ℝ)⁻¹

theorem graph_kernel (G : SimpleGraph ι) [DecidableRel G.Adj] (D : ℝ) (hD : 1 ≤ D)
    (hDeg : ∀ i, ((Finset.univ.filter (G.Adj i)).card : ℝ) ≤ D) :
    ∃ K : Matrix ι ι ℝ,
      (∀ i j, 0 < K i j ∧ K i j = K j i) ∧
      (∀ i, 1 ≤ K i i) ∧
      (∀ i j, G.Adj i j → D⁻¹ ≤ K i j) ∧
      (∀ i, ∑ j, K i j ≤ 6) ∧
      (∀ i j, ∑ z, K i z * K z j ≤ 12 * K i j) := by
  have hDp : 0 < D := by linarith
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  let A := graphSeed G D
  have hd (i j : ι) : 0 ≤ (if i = j then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hp (i j : ι) : 0 ≤ (if G.Adj i j then D⁻¹ else 0) := by
    split_ifs <;> positivity
  have hA (i j : ι) : 0 < A i j :=
    add_pos_of_nonneg_of_pos (add_nonneg (hd i j) (hp i j)) (inv_pos.2 hc)
  have hS (i j : ι) : A i j = A j i := by
    have hI : (if i = j then (1 : ℝ) else 0) = (if j = i then 1 else 0) := by
      by_cases h : i = j <;> simp [h, Ne.symm]
    have hG : G.Adj i j ↔ G.Adj j i := ⟨fun h => h.symm, fun h => h.symm⟩
    have hP : (if G.Adj i j then D⁻¹ else 0) = (if G.Adj j i then D⁻¹ else 0) := by
      by_cases h : G.Adj i j <;> simp [h, hG.symm]
    simp only [A, graphSeed, hI, hP]
  have hR (i : ι) : ∑ j, A i j ≤ 3 := by
    have hI : ∑ j : ι, (if i = j then (1 : ℝ) else 0) = 1 := by
      simp
    have hP : ∑ j : ι, (if G.Adj i j then D⁻¹ else 0) ≤ 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (hDeg i) (inv_nonneg.2 hDp.le)).trans
        (mul_inv_cancel₀ hDp.ne').le
    have hU : ∑ _j : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using mul_inv_cancel₀ hc.ne'
    unfold A graphSeed
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hI, hU]
    linarith
  obtain ⟨K, hK, hKR, hKS⟩ := bounded_kernel_majorant A (fun i j => (hA i j).le) hS hR
  refine ⟨K, ?_, ?_, ?_, hKR, ?_⟩
  · intro i j
    exact ⟨(hA i j).trans_le (hK i j).1, (hK i j).2⟩
  · intro i
    refine le_trans ?_ (hK i i).1
    change 1 ≤ (if i = i then (1 : ℝ) else 0) +
      (if G.Adj i i then D⁻¹ else 0) + (Fintype.card ι : ℝ)⁻¹
    have hOne : (if i = i then (1 : ℝ) else 0) = 1 := by simp
    rw [hOne]
    linarith [hp i i, inv_nonneg.2 hc.le]
  · intro i j hij
    refine le_trans ?_ (hK i j).1
    change D⁻¹ ≤ (if i = j then (1 : ℝ) else 0) +
      (if G.Adj i j then D⁻¹ else 0) + (Fintype.card ι : ℝ)⁻¹
    rw [ite_eq_left hij]
    linarith [hd i j, inv_nonneg.2 hc.le]
  · intro i j
    linarith [hKS i j, (hA i j).le]

omit [DecidableEq ι] [Nonempty ι] in
theorem attenuated_convolution [MetricSpace ι] (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j) {C η : ℝ} (hη : 0 ≤ η)
    (hC : ∀ i j, ∑ z, K i z * K z j ≤ C * K i j) (i j : ι) :
    let F := fun x y => Real.exp (-η * dist x y) * K x y
    ∑ z, F i z * F z j ≤ C * F i j := by
  let e := fun x y : ι => Real.exp (-η * dist x y)
  calc
    _ ≤ ∑ z, e i j * (K i z * K z j) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have htri : -η * dist i z + -η * dist z j ≤ -η * dist i j := by
        rw [← mul_add]
        exact mul_le_mul_of_nonpos_left (dist_triangle i z j) (neg_nonpos.mpr hη)
      have hExp : e i z * e z j ≤ e i j := by
        dsimp only [e]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 htri
      change (e i z * K i z) * (e z j * K z j) ≤ _
      calc
        _ = (e i z * e z j) * (K i z * K z j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hExp (mul_nonneg (hK i z) (hK z j))
    _ = e i j * (∑ z, K i z * K z j) := by rw [Finset.mul_sum]
    _ ≤ e i j * (C * K i j) := mul_le_mul_of_nonneg_left (hC i j) (Real.exp_pos _).le
    _ = _ := by change _ = C * (e i j * K i j); ring

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MetricSpace ι]
  {d : ι → ℕ} {a b : ℝ}

private theorem foldr_max_le {α : Type*} (L : List α) (f : α → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ x ∈ L, f x ≤ T) :
    L.foldr (fun x m => max (f x) m) 0 ≤ T := by
  induction L with
  | nil => exact hT
  | cons x L ih =>
    exact max_le (h x (List.mem_cons_self)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

omit [Nonempty ι] [MetricSpace ι] in
private theorem pair_le_self (Φ : Interaction d a b) (i j : ι) (r : ℝ) :
    Φ.pairStrength i j r ≤ Φ.pairStrength i i r := by
  unfold Interaction.pairStrength
  refine Finset.sum_le_sum fun Z _ => ?_
  by_cases hi : i ∈ Z <;> by_cases hj : j ∈ Z <;> simp [hi, hj]

omit [Nonempty ι] [MetricSpace ι] in
private theorem pair_eq_zero (Φ : Interaction d a b) (i j : ι) (r : ℝ)
    (h : ∀ Z, i ∈ Z → j ∈ Z → Φ.term Z r = 0) :
    Φ.pairStrength i j r = 0 := by
  unfold Interaction.pairStrength
  refine Finset.sum_eq_zero fun Z _ => ?_
  by_cases hZ : i ∈ Z ∧ j ∈ Z
  · simp [hZ, h Z hZ.1 hZ.2]
  · simp [hZ]

theorem nearest_neighbor_rate (G : SimpleGraph ι) [DecidableRel G.Adj]
    (Φ : Interaction d a b) (D η J₀ : ℝ) (hD : 1 ≤ D) (hη : 0 < η) (hJ : 0 ≤ J₀)
    (hDeg : ∀ i, ((Finset.univ.filter (G.Adj i)).card : ℝ) ≤ D)
    (hDist : ∀ i j, G.Adj i j → dist i j ≤ 1)
    (hBudget : ∀ r ∈ Icc a b, ∀ i, Φ.pairStrength i i r ≤ J₀)
    (hLocal : ∀ r ∈ Icc a b, ∀ Z i j, i ∈ Z → j ∈ Z → i ≠ j →
      ¬G.Adj i j → Φ.term Z r = 0) :
    ∃ K₀ : Matrix ι ι ℝ,
      (∀ i j, 0 < K₀ i j ∧ K₀ i j = K₀ j i) ∧
      (∀ i, ∑ j, K₀ i j ≤ 6) ∧
      let K := fun i j => Real.exp (-η * dist i j) * K₀ i j
      (∀ i j, 0 < K i j) ∧
      (∀ i j, ∑ z, K i z * K z j ≤ 12 * K i j) ∧
      (∀ r ∈ Icc a b, Φ.finiteRate K r ≤ J₀ * D * Real.exp η) := by
  obtain ⟨K₀, hK₀, hDiag, hEdge, hRow, hConv⟩ := graph_kernel G D hD hDeg
  let K := fun i j => Real.exp (-η * dist i j) * K₀ i j
  have hK (i j : ι) : 0 < K i j := mul_pos (Real.exp_pos _) (hK₀ i j).1
  refine ⟨K₀, hK₀, hRow, hK, attenuated_convolution K₀ (fun i j => (hK₀ i j).1.le) hη.le hConv, ?_⟩
  intro r hr
  let T := J₀ * D * Real.exp η
  have hDp : 0 < D := by linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hJle : J₀ ≤ T := by
    dsimp [T]
    have he : 1 ≤ Real.exp η := Real.one_le_exp_iff.mpr hη.le
    calc
      J₀ = J₀ * 1 := (mul_one _).symm
      _ ≤ J₀ * D := mul_le_mul_of_nonneg_left hD hJ
      _ = (J₀ * D) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg hJ hDp.le)
  have hB (i j : ι) : Φ.pairStrength i j r ≤ T * K i j := by
    by_cases hij : i = j
    · subst j
      have hi : 1 ≤ K i i := by simpa [K] using hDiag i
      exact ((hBudget r hr i).trans hJle).trans
        (by simpa using mul_le_mul_of_nonneg_left hi hT)
    · by_cases hG : G.Adj i j
      · have hd : -η ≤ -η * dist i j := by
          simpa only [mul_one] using
            mul_le_mul_of_nonpos_left (hDist i j hG) (neg_nonpos.2 hη.le)
        have hh : Real.exp (-η) * D⁻¹ ≤ K i j :=
          mul_le_mul (Real.exp_le_exp.2 hd) (hEdge i j hG)
            (inv_nonneg.2 hDp.le) (Real.exp_pos _).le
        have hcancel : T * (Real.exp (-η) * D⁻¹) = J₀ := by
          dsimp [T]
          rw [Real.exp_neg]
          field_simp [hDp.ne', Real.exp_ne_zero η]
        have hT' := mul_le_mul_of_nonneg_left hh hT
        rw [hcancel] at hT'
        exact ((pair_le_self Φ i j r).trans (hBudget r hr i)).trans hT'
      · rw [pair_eq_zero Φ i j r (fun Z hi hj => hLocal r hr Z i j hi hj hij hG)]
        exact mul_nonneg hT (hK i j).le
  unfold Interaction.finiteRate
  exact foldr_max_le _ _ hT fun p _ => (div_le_iff₀ (hK p.1 p.2)).2 (hB p.1 p.2)

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone
