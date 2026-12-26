module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.JetBounds
public import TruthMines.Results.WilsonThinSlope.Fourier


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Complex (I)

def dft (n : ℕ) (p : ℝ) (v : ℕ → Jet) : Jet :=
  (n : ℂ)⁻¹ • ∑ j ∈ Finset.range n, phase (j * p) • v j

def paired {E : Type*} [AddCommMonoid E] [Module ℂ E] (B : Jet → Jet → E) : Prop :=
  (∀ (a b : ℂ) (x y : Jet), B (a • x) (b • y) = (a * conj b) • B x y) ∧
  (∀ (n : ℕ) (x y : ℕ → Jet), B (∑ i ∈ Finset.range n, x i)
    (∑ j ∈ Finset.range n, y j) =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, B (x i) (y j))

lemma dft_inner {E : Type*} [AddCommMonoid E] [Module ℂ E] {B : Jet → Jet → E}
    (hB : paired B) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) (v : ℕ → Jet) :
    ∑ j ∈ band n, B (dft n (sample n x j) v) (dft n (sample n x j) v) =
      (n : ℂ)⁻¹ • ∑ a ∈ Finset.range n, B (v a) (v a) := by
  simp only [dft, hB.1, hB.2, map_inv₀, map_natCast, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have he (a : ℕ) (ha : a ∈ Finset.range n) :
      (∑ j ∈ band n, ∑ b ∈ Finset.range n,
        (phase (a * sample n x j) * conj (phase (b * sample n x j))) • B (v a) (v b)) =
          (n : ℂ) • B (v a) (v a) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single_of_mem a ha]
    · rw [← Finset.sum_smul, phase_orth hn x (Finset.mem_range.mp ha) (Finset.mem_range.mp ha),
        ite_eq_left rfl]
    · intro b hb hba
      rw [← Finset.sum_smul, phase_orth hn x (Finset.mem_range.mp ha) (Finset.mem_range.mp hb),
        ite_eq_right hba.symm, zero_smul]
  rw [Finset.sum_congr rfl he, ← Finset.smul_sum, smul_smul]
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma jet_paired : paired (fun u v => mul u (dagger v)) := by
  constructor
  · intro a b x y
    have h : dagger (b • y) = conj b • dagger y := by
      funext i
      simp [dagger]
    dsimp only
    rw [h, mul_scale_left, mul_scale_right, smul_smul]
  · intro n x y
    have hd : dagger (∑ j ∈ Finset.range n, y j) =
        ∑ j ∈ Finset.range n, dagger (y j) := by
      funext i
      simp [dagger, Finset.sum_apply]
    dsimp only
    rw [hd]
    change jetMul (∑ i ∈ Finset.range n, x i) _ = _
    simp only [map_sum, sum_apply]
    rw [Finset.sum_comm]
    rfl

lemma coord_paired (k : Fin 10) : paired (fun u v => u k * conj (v k)) := by
  constructor
  · intro a b x y
    simp
    ring
  · intro n x y
    simp [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]

def seed (i : Axis) (t : ℝ) : Jet := line i 1 (I * t) (-(t:ℂ)^2)

lemma wire_dft (i : Axis) (n : ℕ) (d : ℝ) (p : X) :
    wire n d p i = dft n (p i) (fun j => seed i (j*d)) := by
  unfold wire dft
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp
  funext k
  fin_cases k <;> simp [seed, line, jet] <;> split_ifs <;> ring

lemma seed_unit (i : Axis) (t : ℝ) : mul (seed i t) (dagger (seed i t)) = atom 1 := by
  funext k
  fin_cases k <;> simp [seed, line, jet, mul, dagger, atom] <;> split_ifs <;>
    (try simp) <;> (try ring_nf) <;> (try simp [Complex.I_sq])
  all_goals subst i; contradiction

lemma dft_unit {n : ℕ} (hn : 2 ≤ n) (x d : ℝ) (i : Axis) :
    let v := fun j : ℕ => seed i (j*d)
    ∑ j ∈ band n, mul (dft n (sample n x j) v) (dagger (dft n (sample n x j) v)) =
      atom 1 := by
  let v := fun j : ℕ => seed i (j*d)
  have h := dft_inner jet_paired hn x v
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [v, seed_unit, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn'] at h
  exact h
end

end TruthMines.Results.WilsonThinSlope
