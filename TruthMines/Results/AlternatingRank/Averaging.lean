module

public import TruthMines.Results.AlternatingRank.Bilinear
public import Mathlib.LinearAlgebra.Alternating.Curry

/-! Pairwise specialization of arbitrarily many alternating slots. -/

@[expose] public section

open Matrix

namespace TruthMines.AlternatingRank

variable {ι m n : Type*} {K : Type*} [Field K] {k : ℕ}

private def atHead (A : (ι → K) [⋀^Fin (k+1)]→ₗ[K] Matrix m n K)
    (v : Fin k → ι → K) : (ι → K) →ₗ[K] Matrix m n K where
  toFun x := A.curryLeft x v
  map_add' x y := by rw [map_add, _root_.add_apply]
  map_smul' t x := by rw [map_smul, _root_.smul_apply, RingHom.id_apply]

private def atPair (A : (ι → K) [⋀^Fin (k+2)]→ₗ[K] Matrix m n K)
    (v : Fin k → ι → K) : (ι → K) →ₗ[K] (ι → K) →ₗ[K] Matrix m n K where
  toFun x := atHead (A.curryLeft x) v
  map_add' x y := by rw [map_add]; rfl
  map_smul' t x := by rw [map_smul]; rfl

variable [Fintype ι] [Fintype m] [Fintype n]

private noncomputable def mass (A : (ι → K) [⋀^Fin k]→ₗ[K] Matrix m n K) :=
  ∑ s : Fin k → Finset ι, (A (point K ∘ s)).rank

omit [Fintype m] in
private theorem mass_head (A : (ι → K) [⋀^Fin (k+1)]→ₗ[K] Matrix m n K) :
    mass A = ∑ s : Finset ι, mass (A.curryLeft (point K s)) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Finset ι)
  unfold mass
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [AlternatingMap.curryLeft_apply_apply]
  congr 2
  funext i
  cases i using Fin.cases <;> simp [e]

variable [CharP K 2]

private theorem step (A : (ι → K) [⋀^Fin (k+2)]→ₗ[K] Matrix m n K)
    (v : Fin (k+2) → ι → K) :
    3 * Fintype.card (Finset ι)^2 * (A v).rank ≤
      8 * ∑ s : Finset ι, ∑ t : Finset ι,
        (((A.curryLeft (point K s)).curryLeft (point K t)) (Fin.tail (Fin.tail v))).rank := by
  let w := Fin.tail (Fin.tail v)
  have he (x : ι → K) : atPair A w x x = 0 := by
    change (A.curryLeft x).curryLeft x w = 0
    rw [AlternatingMap.curryLeft_same]
    rfl
  have hh : atPair A w (v 0) (Fin.tail v 0) = A v := by
    change A (vecCons (v 0) (vecCons (Fin.tail v 0) (Fin.tail (Fin.tail v)))) = _
    congr 1
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [← hh]
  exact bilinear_rank _ he _ _

private theorem iterate (k : ℕ) (A : (ι → K) [⋀^Fin k]→ₗ[K] Matrix m n K)
    (v : Fin k → ι → K) :
    3^(k/2) * Fintype.card (Finset ι)^k * (A v).rank ≤
      8^(k/2) * 2^(k%2) * mass A := by
  match k with
  | 0 =>
    have h : (A v).rank = mass A := by
      unfold mass
      rw [Fintype.sum_unique]
      exact congrArg (fun w => (A w).rank) (Subsingleton.elim _ _)
    simp [h]
  | 1 =>
    have he : atHead A (Fin.tail v) (v 0) = A v := by
      change A (vecCons (v 0) (Fin.tail v)) = _
      congr 1
      funext i
      fin_cases i
      rfl
    have ht (s : Finset ι) :
        (atHead A (Fin.tail v) (point K s)).rank = mass (A.curryLeft (point K s)) := by
      unfold mass
      rw [Fintype.sum_unique]
      exact congrArg (fun w => (A.curryLeft (point K s) w).rank) (Subsingleton.elim _ _)
    have h := linear_rank (atHead A (Fin.tail v)) (v 0)
    rw [he] at h
    simp only [ht, ← mass_head] at h
    simpa using h
  | k+2 =>
    let N := Fintype.card (Finset ι)
    have h := step A v
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun s (_ : s ∈ Finset.univ) =>
      Finset.sum_le_sum (s := Finset.univ) fun t (_ : t ∈ Finset.univ) =>
        iterate k ((A.curryLeft (point K s)).curryLeft (point K t)) (Fin.tail (Fin.tail v))
    simp only [← Finset.mul_sum, ← mass_head] at hsum
    rw [Nat.add_div_right k (by decide : 0 < 2), Nat.add_mod_right,
      pow_succ (3 : ℕ), pow_succ (8 : ℕ), pow_add]
    calc
      _ = (3^(k/2) * N^k) * (3 * N^2 * (A v).rank) := by unfold N; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
      _ = 8 * ((3^(k/2) * N^k) * _) := by rw [mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left 8 hsum
      _ = _ := by ring

/-- For alternating matrix-valued multilinear maps in characteristic two,
the mean on binary inputs bounds every rank by a factor of 8/3 per
pair of slots and 2 for a leftover slot. -/
theorem binary_mean (A : (ι → K) [⋀^Fin k]→ₗ[K] Matrix m n K)
    (v : Fin k → ι → K) :
    3^(k/2) * Fintype.card (Finset ι)^k * (A v).rank ≤
      8^(k/2) * 2^(k%2) * ∑ s : Fin k → Finset ι, (A (point K ∘ s)).rank :=
  iterate k A v

/-- In particular, a uniform bound on the binary grid controls the rank
at arbitrary points, including a tuple of formal indeterminates. -/
theorem binary_max (A : (ι → K) [⋀^Fin k]→ₗ[K] Matrix m n K)
    (v : Fin k → ι → K) (r : ℕ)
    (h : ∀ s : Fin k → Finset ι, (A (point K ∘ s)).rank ≤ r) :
    3^(k/2) * (A v).rank ≤ 8^(k/2) * 2^(k%2) * r := by
  have hh := binary_mean A v
  have hr := Finset.sum_le_sum (s := Finset.univ) fun s _ => h s
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin] at hr
  have he := hh.trans (Nat.mul_le_mul_left _ hr)
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card (Finset ι)^k) _
    (pow_pos Fintype.card_pos _)
  rw [← mul_assoc, mul_comm (Fintype.card (Finset ι)^k),
    mul_left_comm (Fintype.card (Finset ι)^k)]
  exact he

end TruthMines.AlternatingRank
