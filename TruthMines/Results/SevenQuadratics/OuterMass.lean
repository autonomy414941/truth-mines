module

public import TruthMines.Results.SevenQuadratics.OuterFiber
public import TruthMines.Results.SevenQuadratics.BinControl
public import TruthMines.Results.SevenQuadratics.PairMass

/-!
Square mass of a pair of correlations over all the samples in a unit
interval of offsets, with the three spacing factors kept on the left.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {Q : Form} {i j : I} {M X q J : ℕ} [NeZero q]

lemma span_cost (hQ : Q.Generic) (hij : i ≠ j) (hq : q ≤ X) :
    ∑ y ∈ spanBox X ×ˢ spanBox X, cost (Q.pivot i j (y.1:ZMod q) (y.2:ZMod q)) ≤
      9 * Q.height * #q.divisors * X^2 := by
  have hc : #(spanBox X) ≤ 3*X := by
    have := NeZero.pos q
    rw [spanBox,Int.card_Icc]
    omega
  have hu (u : ℤ) :
      ∑ v ∈ spanBox X, cost (Q.pivot i j (u:ZMod q) (v:ZMod q)) ≤
        3*X * Q.height * #q.divisors := by
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos q)
    rw [mul_sum]
    calc
      _ ≤ ∑ v : ZMod q, 3*X * cost (Q.pivot i j (u:ZMod q) v) := by
        apply sum_count_all (fun v : ℤ ↦ (v:ZMod q))
        intro v s hs he
        have h : q * #s ≤ 3*X := by
          have hd := residue_count (q := q) (j := 1) (D := 2*X) (s := s)
            (fun _ hx _ hy ↦ (he _ hx).trans (he _ hy).symm) (by
              intro x hx y hy
              have := mem_Icc.mp (hs hx)
              have := mem_Icc.mp (hs hy)
              rw [Nat.cast_one,one_mul]
              omega)
          rw [mul_one] at hd
          omega
        calc
          _ = ∑ _x ∈ s, q * cost (Q.pivot i j (u:ZMod q) v) :=
            sum_congr rfl fun x hx ↦ by rw [he x hx]
          _ = q * #s * cost (Q.pivot i j (u:ZMod q) v) := by
            rw [sum_const,smul_eq_mul]; ring
          _ ≤ _ := Nat.mul_le_mul_right _ h
      _ ≤ 3*X * (Q.height * (q * #q.divisors)) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_pivot hQ hij _)
      _ = _ := by ring
  rw [sum_product]
  calc
    _ ≤ ∑ _u ∈ spanBox X, 3*X * Q.height * #q.divisors := sum_le_sum fun u _ ↦ hu u
    _ ≤ 3*X * (3*X * Q.height * #q.divisors) := by
      rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc
    _ = _ := by ring

variable [NeZero M] [NeZero X]
  {U : Finset (Shift M X)} {r : Sample M X → ℕ} {f : I → ℤ → ℂ}

def outerG (Q : Form) (f : I → ℤ → ℂ) (i : I) (s : Shift M X) :=
  corrVal s.1 (f i) (s.2 i) (row (Q.N i) s.2)

omit [NeZero q] in
lemma outerG_nonneg (Q : Form) (f : I → ℤ → ℂ) (i : I) (s : Shift M X) :
    0 ≤ outerG Q f i s := by unfold outerG corrVal; positivity

lemma outer_slots (hQ : Q.Generic) (hij : i ≠ j)
    (ht : ∀ s ∈ U, tested Q s) (ha : ∀ s ∈ U, Arc s.1 q J (r s.1))
    (hf : ∀ i x, x ∈ interval X → ‖f i x‖ ≤ 1) {u v : ℤ}
    (hu' : u ∈ spanBox X) (hv' : v ∈ spanBox X)
    (hu : ∀ s ∈ U, s.2 i = u) (hv : ∀ s ∈ U, s.2 j = v) :
    ∑ s ∈ U, ((q:ℝ)*J)^3 * (outerG Q f i s * outerG Q f j s)^2 ≤
      (Q.outerCost M:ℝ) * cost (Q.pivot i j (u:ZMod q) (v:ZMod q)) * (X:ℝ)^3 * 514^2 := by
  let D := (Q.outerCost M:ℝ) * cost (Q.pivot i j (u:ZMod q) (v:ZMod q)) * (X:ℝ)^3
  have hd : 0 ≤ D := by unfold D; positivity
  let W := fun z : Plane (ZMod X) ↦ (corrBin (f i) u z.1 * corrBin (f j) v z.2)^2
  calc
    _ ≤ ∑ z : Plane (ZMod X), D * W z := by
      apply sum_count_all (fun s : Shift M X ↦ (slot Q i s,slot Q j s))
      intro z V hV he
      simp only [Prod.ext_iff] at he
      have hb : ((q:ℝ)*J)^3 * #V ≤ D := by
        unfold D
        exact_mod_cast outer_fiber hQ hij (fun s hs ↦ ht s (hV hs))
          (fun s hs ↦ ha s (hV hs)) hu' hv' (fun s hs ↦ hu s (hV hs))
          (fun s hs ↦ hv s (hV hs)) (fun s hs ↦ (he s hs).1) (fun s hs ↦ (he s hs).2)
      calc
        _ ≤ ∑ _s ∈ V, ((q:ℝ)*J)^3 * W z := by
          apply sum_le_sum
          intro s hs
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (mul_nonneg (outerG_nonneg _ _ _ _) (outerG_nonneg _ _ _ _))
          rw [← (he s hs).1,← (he s hs).2,← hu s (hV hs),← hv s (hV hs)]
          exact mul_le_mul (corrVal_bound _ _ _ _) (corrVal_bound _ _ _ _)
            (outerG_nonneg _ _ _ _) (envelope_nonneg _ _ _)
        _ = ((q:ℝ)*J)^3 * #V * W z := by rw [sum_const,nsmul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hd
      simp only [W,Fintype.sum_prod_type,mul_pow,← mul_sum,← sum_mul]
      rw [sq (514:ℝ)]
      exact mul_le_mul (corrBin_sq (hf i) u) (corrBin_sq (hf j) v)
        (sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)

def Form.massCost (Q : Form) (M : ℕ) : ℝ := Q.outerCost M * 9 * Q.height * (514:ℝ)^2

lemma outer_pair (hQ : Q.Generic) (hij : i ≠ j)
    (ht : ∀ s ∈ U, tested Q s) (ha : ∀ s ∈ U, Arc s.1 q J (r s.1))
    (hq : q ≤ X) (hf : ∀ i x, x ∈ interval X → ‖f i x‖ ≤ 1) :
    ((q:ℝ)*J)^3 * ∑ s ∈ U, (outerG Q f i s * outerG Q f j s)^2 ≤
      Q.massCost M * #q.divisors * (X:ℝ)^5 := by
  let T := spanBox X ×ˢ spanBox X
  let F := fun y : Plane ℤ ↦ cost (Q.pivot i j (y.1:ZMod q) (y.2:ZMod q))
  have hc : ∑ y ∈ T, (F y:ℝ) ≤ 9 * (Q.height:ℝ) * #q.divisors * (X:ℝ)^2 := by
    exact_mod_cast span_cost hQ hij hq
  rw [mul_sum]
  calc
    _ ≤ ∑ y ∈ T, (Q.outerCost M:ℝ) * F y * (X:ℝ)^3 * 514^2 := by
      apply sum_count (fun s : Shift M X ↦ (s.2 i, s.2 j))
      · intro s hs
        have h := mem_cube.mp (tested_data _ (ht s hs)).1
        exact mem_product.mpr ⟨h i,h j⟩
      intro y hy V hV he
      simp only [Prod.ext_iff] at he
      exact outer_slots hQ hij (fun s hs ↦ ht s (hV hs)) (fun s hs ↦ ha s (hV hs))
        hf (mem_product.mp hy).1 (mem_product.mp hy).2 (fun s hs ↦ (he s hs).1)
        (fun s hs ↦ (he s hs).2)
    _ ≤ (Q.outerCost M:ℝ) * (9 * (Q.height:ℝ) * #q.divisors * (X:ℝ)^2) * (X:ℝ)^3 * 514^2 := by
      rw [← sum_mul,← sum_mul,← mul_sum]
      gcongr
    _ = _ := by unfold Form.massCost; ring

end TruthMines.Results.SevenQuadratics
