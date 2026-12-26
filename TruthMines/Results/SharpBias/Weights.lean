module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Data.Matrix.Basic

/-! Bidegrees, taking a weight component of a polynomial system and setting one
coordinate equal to zero. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open MvPolynomial Finset Matrix
noncomputable section

variable {K σ ι : Type*} [Field K]
abbrev Poly (σ K : Type*) [Field K] := MvPolynomial σ K
abbrev Deg := ℕ × ℕ
abbrev xy : Deg := (1, 1)
abbrev dx : Deg := (1, 0)
abbrev dy : Deg := (0, 1)

def Pure (w : σ → Deg) (m : Deg) (v : ι → Poly σ K) : Prop :=
  ∀ i, IsWeightedHomogeneous w (v i) m

variable {w : σ → Deg} {m n : Deg}

theorem Pure.times {v : ι → Poly σ K} (hv : Pure w m v)
    {p : Poly σ K} (hp : IsWeightedHomogeneous w p n) : Pure w (n + m) (p • v) :=
  fun i => hp.mul (hv i)

theorem Pure.coord {v : ι → Poly σ K} (hv : Pure w m v) (j : σ) (k : ℕ) :
    Pure w (k • w j + m) ((X j : Poly σ K) ^ k • v) := hv.times ((isWeightedHomogeneous_X K w j).pow k)

theorem Pure.zero_of_unused {v : ι → Poly σ K} (hv : Pure w m v)
    (a : Deg →+ ℕ) (ha : ∀ i, a (w i) = 0) (hm : a m ≠ 0) : v = 0 := by
  funext i
  apply (hv i).eq_zero_of_no_monomials
  intro d hd
  apply hm
  rw [← hd, Finsupp.weight_apply, Finsupp.sum, map_sum]
  apply sum_eq_zero
  intro i hi
  rw [map_nsmul, ha, smul_zero]

private theorem component_mul {p : Poly σ K} (hp : IsWeightedHomogeneous w p m)
    (q : Poly σ K) (n : Deg) :
    weightedHomogeneousComponent w (m + n) (p * q) =
      p * weightedHomogeneousComponent w n q := by
  induction q using MvPolynomial.induction_on' with
  | add q r hq hr => rw [mul_add, map_add, hq, hr, map_add, mul_add]
  | monomial d r =>
    have h := isWeightedHomogeneous_monomial w d r rfl
    by_cases he : n = Finsupp.weight w d
    · subst n
      rw [(hp.mul h).weightedHomogeneousComponent_same, h.weightedHomogeneousComponent_same]
    · rw [(hp.mul h).weightedHomogeneousComponent_ne _ (by simpa using he),
        h.weightedHomogeneousComponent_ne _ he, mul_zero]

theorem pure_preimage [Fintype ι] {D : Matrix ι ι (Poly σ K)}
    (hD : ∀ i j, IsWeightedHomogeneous w (D i j) m)
    {v : ι → Poly σ K} (hv : Pure w (m + n) v)
    (hex : ∃ z, D *ᵥ z = v) : ∃ z, Pure w n z ∧ D *ᵥ z = v := by
  obtain ⟨z, rfl⟩ := hex
  refine ⟨fun i => weightedHomogeneousComponent w n (z i),
    fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  funext i
  have he := (hv i).weightedHomogeneousComponent_same
  simp only [mulVec, dotProduct, map_sum, component_mul (hD i _)] at he ⊢
  exact he

variable [DecidableEq σ]

def kill (j : σ) : Poly σ K →+* Poly σ K :=
  eval₂Hom C (fun i => if i = j then 0 else X i)

@[simp] theorem kill_X (i j : σ) :
    kill j (X i : Poly σ K) = if i = j then 0 else X i := by
  simp [kill]

@[simp] theorem kill_C (j : σ) (a : K) : kill j (C a) = C a := by
  simp [kill]

theorem kill_dvd (j : σ) (p : Poly σ K) : X j ∣ p - kill j p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, kill_X]
    split_ifs with h
    · simp [h]
    · rw [← sub_mul]
      exact dvd_mul_of_dvd_left hp _

theorem kill_hom {w' : σ → Deg} {j : σ} (hw : ∀ i, i ≠ j → w' i = w i)
    {p : Poly σ K} (hp : IsWeightedHomogeneous w p m) :
    IsWeightedHomogeneous w' (kill j p) m := by
  classical
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | monomial d r hd =>
    by_cases hj : j ∈ d.support
    · rw [monomial_eq, Finsupp.prod, map_mul, map_prod, prod_eq_zero hj, mul_zero]
      · exact isWeightedHomogeneous_zero _ _ _
      · simp [Finsupp.mem_support_iff.mp hj]
    · have hfix : kill j (monomial d r) = monomial d r := by
        rw [monomial_eq, Finsupp.prod, map_mul, map_prod, kill_C]
        congr 1
        apply prod_congr rfl
        intro i hi
        have hne : i ≠ j := by rintro rfl; contradiction
        simp [hne]
      rw [hfix]
      apply isWeightedHomogeneous_monomial
      rw [← hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
      apply sum_congr rfl
      intro i hi
      rw [hw i (by rintro rfl; contradiction)]

end
end TruthMines.Results.SharpBias
