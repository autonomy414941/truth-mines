module

public import TruthMines.Results.MultiplicativeComplexity.Statement
import TruthMines.Results.MultiplicativeComplexity.CircuitEval
import TruthMines.Results.MultiplicativeComplexity.ANF
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Lower Bounds: `MC(Qmap) ≥ 6` and `qMC(Qmap) ≥ 7`

Following the exterior-algebra / ANF proof of Obuchi (2026):
- Every element of `W = span {q₀, q₁, q₂, q₃, q₄}` has zero `x₄ x₅` coefficient.
- Every element of `W \ S` (where `S = span {q₀, q₁, q₂}`) has linearly independent mixed
  `(x₄, x₅)`-coefficient vectors `u, v ∈ 𝔽₂⁴`, and the three nonzero cosets of `S` in `W` define
  three planes in `𝔽₂⁴` with pairwise trivial intersection.
- `MC(Qmap) ≥ 6`: in any circuit of size `≤ 5` computing `Qmap`, the quadratic parts of the gates
  span `W` (hence lie in `W`). The first gate whose quadratic part lies in `W \ S` multiplies two
  functions with zero `xᵢ x₄` and `xᵢ x₅` coefficients; its zero `x₄ x₅` coefficient forces its
  mixed vectors `u, v` to be dependent, contradiction.
- `qMC(Qmap) ≥ 7`: if `W` is covered by at most 6 decomposable bivectors, the covering space has
  dimension 6 and equals `W ⊔ span {r₀}` for some decomposable `r₀ ∉ W` with `r₀ + w₁, r₀ + w₂`
  decomposable for `w₁, w₂` in two distinct nonzero cosets of `S` in `W`.
  - If `r₀` has zero `x₄ x₅` coefficient, its nonzero `U`-direction lies in both coset planes,
    contradicting pairwise trivial intersection.
  - If `r₀` has unit `x₄ x₅` coefficient, applying two functionals `φ, ψ` vanishing on `S` yields
    contradictory linear equations for every pair of distinct nonzero cosets.
-/

namespace TruthMines.Results.MultiplicativeComplexity

private abbrev Biv := Fin 15 → F

private def pairOfIdx : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)
  | 6 => (0, 4) | 7 => (1, 4) | 8 => (2, 4) | 9 => (3, 4)
  | 10 => (0, 5) | 11 => (1, 5) | 12 => (2, 5) | 13 => (3, 5)
  | 14 => (4, 5)

private def uIdx : Fin 4 → Fin 15
  | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 9

private def vIdx : Fin 4 → Fin 15
  | 0 => 10 | 1 => 11 | 2 => 12 | 3 => 13

private def to5 (a : Fin 3) : Fin 5 := ⟨a.val, by omega⟩
private def to6 (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩

private def quadBiv (f : (Fin 6 → F) → F) : Biv :=
  fun k => quadCoef f (pairOfIdx k).1 (pairOfIdx k).2

private def wedge (a b : Fin 6 → F) : Biv :=
  fun k => a (pairOfIdx k).1 * b (pairOfIdx k).2 + a (pairOfIdx k).2 * b (pairOfIdx k).1

private def Decomp (w : Biv) : Prop :=
  ∃ a b : Fin 6 → F, w = wedge a b

private def qVec (a : Fin 5) : Biv :=
  match a with
  | 0 => ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => ![0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0]
  | 4 => ![0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0]

private theorem quadBiv_Qmap (a : Fin 5) : quadBiv (fun x => Qmap x a) = qVec a := by
  funext k
  fin_cases a <;> fin_cases k <;>
    simp [quadBiv, pairOfIdx, quadCoef, Qmap, basis6, qVec]

private theorem quadBiv_affine_evalBelow {g : ℕ} (A : Affine (Fin 6) g) (bound : ℕ)
    (v : Fin g → (Fin 6 → F) → F) :
    quadBiv (fun x => A.evalBelow x bound (fun k _ => v k x)) =
      ∑ k : Fin g, (if k.val < bound then A.gat k • quadBiv (v k) else 0) := by
  funext idx
  simp only [quadBiv, quadCoef_affine_evalBelow, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> rfl

private def Wsub : Submodule F Biv := Submodule.span F (Set.range qVec)

private def Ssub : Submodule F Biv :=
  Submodule.span F (Set.range (fun a : Fin 3 => qVec (to5 a)))

private theorem mem_Wsub_exists_coords {w : Biv} (hw : w ∈ Wsub) :
    ∃ c : Fin 5 → F, w = ∑ a : Fin 5, c a • qVec a := by
  rw [Wsub, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  exact ⟨c, rfl⟩

private theorem mem_Ssub_exists_coords {w : Biv} (hw : w ∈ Ssub) :
    ∃ c : Fin 3 → F, w = ∑ a : Fin 3, c a • qVec (to5 a) := by
  rw [Ssub, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  exact ⟨c, rfl⟩

private theorem sum_to_Ssub (c : Fin 5 → F) (h3 : c 3 = 0) (h4 : c 4 = 0) :
    ∑ a : Fin 5, c a • qVec a ∈ Ssub := by
  have heq : ∑ a : Fin 5, c a • qVec a = ∑ a : Fin 3, c (to5 a) • qVec (to5 a) := by
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, h3, h4, zero_smul, add_zero]
    rfl
  rw [heq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem qVec_linearIndependent : LinearIndependent F qVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h14 : c 4 = 0 := by
    have := congr_fun hc 7
    simpa [Fin.sum_univ_five, qVec] using this
  have h15 : c 3 = 0 := by
    have := congr_fun hc 11
    simpa [Fin.sum_univ_five, qVec, h14] using this
  have h12 : c 2 = 0 := by
    have := congr_fun hc 3
    simpa [Fin.sum_univ_five, qVec, h14, h15] using this
  have h23 : c 1 = 0 := by
    have := congr_fun hc 5
    simpa [Fin.sum_univ_five, qVec, h14, h15, h12] using this
  have h01 : c 0 = 0 := by
    have := congr_fun hc 0
    simpa [Fin.sum_univ_five, qVec, h14, h15, h12, h23] using this
  intro a; fin_cases a <;> assumption

private theorem finrank_Wsub : Module.finrank F Wsub = 5 := by
  rw [Wsub, finrank_span_eq_card qVec_linearIndependent, Fintype.card_fin]

private theorem qVec3_linearIndependent : LinearIndependent F (fun a : Fin 3 => qVec (to5 a)) :=
  qVec_linearIndependent.comp to5 (fun a b h => Fin.ext (by simpa [to5] using congr_arg Fin.val h))

private theorem finrank_Ssub : Module.finrank F Ssub = 3 := by
  rw [Ssub, finrank_span_eq_card qVec3_linearIndependent, Fintype.card_fin]

private theorem mem_Wsub_c45 {w : Biv} (hw : w ∈ Wsub) : w 14 = 0 := by
  obtain ⟨c, rfl⟩ := mem_Wsub_exists_coords hw
  simp [Fin.sum_univ_five, qVec]

private theorem mem_Ssub_mixed_zero {w : Biv} (hw : w ∈ Ssub) :
    (∀ i : Fin 4, w (uIdx i) = 0) ∧ (∀ i : Fin 4, w (vIdx i) = 0) := by
  obtain ⟨c, rfl⟩ := mem_Ssub_exists_coords hw
  constructor <;> intro i <;> fin_cases i <;> simp [Fin.sum_univ_three, qVec, uIdx, vIdx, to5]

private theorem exists_minor_ne_zero_of_Wsub_not_Ssub {w : Biv} (hw : w ∈ Wsub) (hs : w ∉ Ssub) :
    ∃ i j : Fin 4, w (uIdx i) * w (vIdx j) + w (uIdx j) * w (vIdx i) ≠ 0 := by
  obtain ⟨c, hc⟩ := mem_Wsub_exists_coords hw
  have hne : ¬ (c 3 = 0 ∧ c 4 = 0) := fun ⟨h3, h4⟩ => hs (hc ▸ sum_to_Ssub c h3 h4)
  have hu : ∀ i : Fin 4, w (uIdx i) = c 3 * qVec 3 (uIdx i) + c 4 * qVec 4 (uIdx i) := by
    intro i; rw [hc]; fin_cases i <;> simp [Fin.sum_univ_five, qVec, uIdx]
  have hv : ∀ i : Fin 4, w (vIdx i) = c 3 * qVec 3 (vIdx i) + c 4 * qVec 4 (vIdx i) := by
    intro i; rw [hc]; fin_cases i <;> simp [Fin.sum_univ_five, qVec, vIdx]
  rcases F_eq_zero_or_one (c 3) with hc3 | hc3 <;> rcases F_eq_zero_or_one (c 4) with hc4 | hc4
  · exact absurd ⟨hc3, hc4⟩ hne
  · refine ⟨0, 3, ?_⟩; rw [hu, hu, hv, hv, hc3, hc4]; decide
  · refine ⟨0, 1, ?_⟩; rw [hu, hu, hv, hv, hc3, hc4]; decide
  · refine ⟨2, 1, ?_⟩; rw [hu, hu, hv, hv, hc3, hc4]; decide

private theorem minor_eq_zero_of_det_zero (p4 p5 q4 q5 : F) (p q : Fin 4 → F)
    (hdet : p4 * q5 + p5 * q4 = 0) (i j : Fin 4) :
    (p i * q4 + q i * p4) * (p j * q5 + q j * p5) +
    (p j * q4 + q j * p4) * (p i * q5 + q i * p5) = 0 := by
  have h2 : (2 : F) = 0 := F_two_eq_zero
  linear_combination (p i * q j + p j * q i) * hdet +
    (p i * p j * q4 * q5 + q i * q j * p4 * p5) * h2

private theorem decomp_minor_eq_zero {w : Biv} (hd : Decomp w) (h45 : w 14 = 0) (i j : Fin 4) :
    w (uIdx i) * w (vIdx j) + w (uIdx j) * w (vIdx i) = 0 := by
  obtain ⟨a, b, rfl⟩ := hd
  have hdet : a 4 * b 5 + a 5 * b 4 = 0 := by
    simpa [wedge, pairOfIdx] using h45
  have hu : ∀ k : Fin 4, wedge a b (uIdx k) = a (to6 k) * b 4 + b (to6 k) * a 4 := by
    intro k; fin_cases k <;> simp [wedge, pairOfIdx, uIdx, to6] <;> ring
  have hv : ∀ k : Fin 4, wedge a b (vIdx k) = a (to6 k) * b 5 + b (to6 k) * a 5 := by
    intro k; fin_cases k <;> simp [wedge, pairOfIdx, vIdx, to6] <;> ring
  rw [hu i, hu j, hv i, hv j]
  exact minor_eq_zero_of_det_zero (a 4) (a 5) (b 4) (b 5)
    (fun k => a (to6 k)) (fun k => b (to6 k)) hdet i j

private theorem decomp_inter_Wsub_le_Ssub {w : Biv} (hw : w ∈ Wsub) (hd : Decomp w) :
    w ∈ Ssub := by
  by_contra hs
  obtain ⟨i, j, hne⟩ := exists_minor_ne_zero_of_Wsub_not_Ssub hw hs
  exact hne (decomp_minor_eq_zero hd (mem_Wsub_c45 hw) i j)

private theorem finrank_span_range_le {n : ℕ} (f : Fin n → Biv) :
    Module.finrank F (Submodule.span F (Set.range f)) ≤ n := by
  have h := finrank_span_le_card (R := F) (s := Set.range f)
  calc Module.finrank F (Submodule.span F (Set.range f))
      ≤ (Set.range f).toFinset.card := by simpa using h
    _ ≤ (Finset.univ : Finset (Fin n)).card := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
    _ = n := by simp


private theorem eq_of_le_of_finrank_eq_biv {U V : Submodule F Biv} (hle : U ≤ V)
    (heq : Module.finrank F U = Module.finrank F V) : U = V :=
  Submodule.eq_of_le_of_finrank_eq hle heq

/-! ## Lower bound 1: `MC(Qmap) ≥ 6` -/

private theorem Wsub_le_gateSpan {C : Circuit (Fin 6) (Fin 5)} (hcomp : Computes C Qmap) :
    Wsub ≤ Submodule.span F (Set.range (fun r : Fin C.size => quadBiv (fun x => C.gateVal x r))) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  have hEq : (fun x => Qmap x a) = (fun x => C.outVal x a) := funext fun x => (hcomp x a).symm
  rw [← quadBiv_Qmap a, hEq]
  have hOut : (fun x => C.outVal x a) =
      (fun x => (C.out a).evalBelow x C.size (fun k _ => C.gateVal x k)) := rfl
  rw [hOut, quadBiv_affine_evalBelow]
  refine Submodule.sum_mem _ fun k _ => ?_
  simp only [k.isLt, ↓reduceIte]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

public theorem six_le_size_of_computes (C : Circuit (Fin 6) (Fin 5)) (hcomp : Computes C Qmap) :
    6 ≤ C.size := by
  by_contra hlt
  have hle : C.size ≤ 5 := by omega
  set G := Submodule.span F (Set.range (fun r : Fin C.size => quadBiv (fun x => C.gateVal x r)))
  have hWG : Wsub ≤ G := Wsub_le_gateSpan hcomp
  have hfinG : Module.finrank F G ≤ C.size :=
    finrank_span_range_le (fun r : Fin C.size => quadBiv (fun x => C.gateVal x r))
  have hfinW : Module.finrank F Wsub = 5 := finrank_Wsub
  have hfinEq : Module.finrank F Wsub = Module.finrank F G := by
    have := Submodule.finrank_mono hWG; omega
  have hGW : Wsub = G := eq_of_le_of_finrank_eq_biv hWG hfinEq
  have hGateInW : ∀ r : Fin C.size, quadBiv (fun x => C.gateVal x r) ∈ Wsub := by
    intro r; rw [hGW]; exact Submodule.subset_span ⟨r, rfl⟩
  have hExists : ∃ n : ℕ, ∃ hn : n < C.size, quadBiv (fun x => C.gateVal x ⟨n, hn⟩) ∉ Ssub := by
    by_contra hall
    push Not at hall
    have hGS : G ≤ Ssub := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hall r.val r.isLt)
    have := Submodule.finrank_mono (hWG.trans hGS)
    rw [finrank_Wsub, finrank_Ssub] at this; omega
  classical
  let n₀ := Nat.find hExists
  obtain ⟨hn₀, hnotS⟩ := Nat.find_spec hExists
  let r₀ : Fin C.size := ⟨n₀, hn₀⟩
  have hPrev : ∀ k : Fin C.size, k.val < n₀ → quadBiv (fun x => C.gateVal x k) ∈ Ssub := by
    intro k hk; by_contra hnot; exact Nat.find_min hExists hk ⟨k.isLt, hnot⟩
  have hInputZero : ∀ (A : Affine (Fin 6) C.size) (i : Fin 4) (m : Fin 6),
      (m = 4 ∨ m = 5) →
      quadCoef (fun x => A.evalBelow x r₀.val (fun j _ => C.gateVal x j)) (to6 i) m = 0 := by
    intro A i m hm
    rw [quadCoef_affine_evalBelow]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · have hmix := mem_Ssub_mixed_zero (hPrev k hk)
      rcases hm with rfl | rfl
      · have hzero : quadBiv (fun x => C.gateVal x k) (uIdx i) = 0 := hmix.1 i
        have hpair : pairOfIdx (uIdx i) = (to6 i, 4) := by fin_cases i <;> rfl
        simp [quadBiv, hpair] at hzero; simp [hzero]
      · have hzero : quadBiv (fun x => C.gateVal x k) (vIdx i) = 0 := hmix.2 i
        have hpair : pairOfIdx (vIdx i) = (to6 i, 5) := by fin_cases i <;> rfl
        simp [quadBiv, hpair] at hzero; simp [hzero]
    · rfl
  let p : (Fin 6 → F) → F := fun x => (C.left r₀).evalBelow x r₀.val (fun j _ => C.gateVal x j)
  let q : (Fin 6 → F) → F := fun x => (C.right r₀).evalBelow x r₀.val (fun j _ => C.gateVal x j)
  have hGateEq : (fun x => C.gateVal x r₀) = (fun x => p x * q x) :=
    funext fun x => C.gateVal_unfold x r₀
  have h45zero_input : ∀ (A : Affine (Fin 6) C.size),
      quadCoef (fun x => A.evalBelow x r₀.val (fun j _ => C.gateVal x j)) 4 5 = 0 := by
    intro A; rw [quadCoef_affine_evalBelow]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · have h14 := mem_Wsub_c45 (hGateInW k)
      simp [quadBiv, pairOfIdx] at h14; simp [h14]
    · rfl
  have hdet : linCoef p 4 * linCoef q 5 + linCoef p 5 * linCoef q 4 = 0 := by
    have h14 : quadBiv (fun x => C.gateVal x r₀) 14 = 0 := mem_Wsub_c45 (hGateInW r₀)
    rw [hGateEq] at h14; simp only [quadBiv, pairOfIdx] at h14
    rwa [quadCoef_mul_of_zero (h45zero_input (C.left r₀)) (h45zero_input (C.right r₀))] at h14
  obtain ⟨i, j, hne⟩ := exists_minor_ne_zero_of_Wsub_not_Ssub (hGateInW r₀) hnotS
  have hu : ∀ k : Fin 4, quadBiv (fun x => C.gateVal x r₀) (uIdx k) =
      linCoef p (to6 k) * linCoef q 4 + linCoef q (to6 k) * linCoef p 4 := by
    intro k; rw [hGateEq]
    have hpair : pairOfIdx (uIdx k) = (to6 k, 4) := by fin_cases k <;> rfl
    simp only [quadBiv, hpair]
    rw [quadCoef_mul_of_zero (hInputZero (C.left r₀) k 4 (Or.inl rfl))
      (hInputZero (C.right r₀) k 4 (Or.inl rfl))]
    ring
  have hv : ∀ k : Fin 4, quadBiv (fun x => C.gateVal x r₀) (vIdx k) =
      linCoef p (to6 k) * linCoef q 5 + linCoef q (to6 k) * linCoef p 5 := by
    intro k; rw [hGateEq]
    have hpair : pairOfIdx (vIdx k) = (to6 k, 5) := by fin_cases k <;> rfl
    simp only [quadBiv, hpair]
    rw [quadCoef_mul_of_zero (hInputZero (C.left r₀) k 5 (Or.inr rfl))
      (hInputZero (C.right r₀) k 5 (Or.inr rfl))]
    ring
  rw [hu i, hu j, hv i, hv j] at hne
  exact hne (minor_eq_zero_of_det_zero (linCoef p 4) (linCoef p 5) (linCoef q 4) (linCoef q 5)
    (fun k => linCoef p (to6 k)) (fun k => linCoef q (to6 k)) hdet i j)

/-! ## Lower bound 2: `qMC(Qmap) ≥ 7` -/

private theorem decomp_c45_zero_factor {r : Biv} (hd : Decomp r) (h45 : r 14 = 0)
    (huv : (∃ i, r (uIdx i) ≠ 0) ∨ (∃ i, r (vIdx i) ≠ 0)) :
    ∃ (l4 l5 : F) (d : Fin 4 → F), d ≠ 0 ∧
      (∀ i : Fin 4, r (uIdx i) = l4 * d i) ∧ (∀ i : Fin 4, r (vIdx i) = l5 * d i) := by
  obtain ⟨a, b, rfl⟩ := hd
  have hdet : a 4 * b 5 + a 5 * b 4 = 0 := by simpa [wedge, pairOfIdx] using h45
  have hu : ∀ i : Fin 4, wedge a b (uIdx i) = a (to6 i) * b 4 + a 4 * b (to6 i) := by
    intro i; fin_cases i <;> simp [wedge, pairOfIdx, uIdx, to6]
  have hv : ∀ i : Fin 4, wedge a b (vIdx i) = a (to6 i) * b 5 + a 5 * b (to6 i) := by
    intro i; fin_cases i <;> simp [wedge, pairOfIdx, vIdx, to6]
  have hex : (a 4 ≠ 0 ∨ a 5 ≠ 0) ∨ (b 4 ≠ 0 ∨ b 5 ≠ 0) := by
    by_contra hall; push Not at hall
    rcases huv with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [hu i, hall.1.1, hall.2.1] at hi; simp at hi
    · rw [hv i, hall.1.2, hall.2.2] at hi; simp at hi
  have factor_of_left (p q : Fin 6 → F) (hp : p 4 ≠ 0 ∨ p 5 ≠ 0)
      (hdet' : p 4 * q 5 + p 5 * q 4 = 0)
      (hu' : ∀ i : Fin 4, wedge a b (uIdx i) = p (to6 i) * q 4 + p 4 * q (to6 i))
      (hv' : ∀ i : Fin 4, wedge a b (vIdx i) = p (to6 i) * q 5 + p 5 * q (to6 i)) :
      ∃ (l4 l5 : F) (d : Fin 4 → F), d ≠ 0 ∧
        (∀ i : Fin 4, wedge a b (uIdx i) = l4 * d i) ∧
        (∀ i : Fin 4, wedge a b (vIdx i) = l5 * d i) := by
    have hmu : ∃ μ : F, q 4 = μ * p 4 ∧ q 5 = μ * p 5 := by
      rcases hp with h4 | h5
      · have hp4 : p 4 = 1 := (F_eq_zero_or_one (p 4)).resolve_left h4
        refine ⟨q 4, by rw [hp4, mul_one], ?_⟩
        have h : ∀ (a b c d : F), a = 1 → a * d + b * c = 0 → d = c * b := by decide
        exact h (p 4) (p 5) (q 4) (q 5) hp4 hdet'
      · have hp5 : p 5 = 1 := (F_eq_zero_or_one (p 5)).resolve_left h5
        refine ⟨q 5, ?_, by rw [hp5, mul_one]⟩
        have h : ∀ (a b c d : F), b = 1 → a * d + b * c = 0 → c = d * a := by decide
        exact h (p 4) (p 5) (q 4) (q 5) hp5 hdet'
    obtain ⟨μ, hq4, hq5⟩ := hmu
    let d : Fin 4 → F := fun i => q (to6 i) + μ * p (to6 i)
    have hU : ∀ i : Fin 4, wedge a b (uIdx i) = p 4 * d i := by
      intro i; rw [hu' i, hq4]; dsimp [d]; ring
    have hV : ∀ i : Fin 4, wedge a b (vIdx i) = p 5 * d i := by
      intro i; rw [hv' i, hq5]; dsimp [d]; ring
    have hdne : d ≠ 0 := by
      intro hd0
      rcases huv with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hU i, hd0] at hi; simp at hi
      · rw [hV i, hd0] at hi; simp at hi
    exact ⟨p 4, p 5, d, hdne, hU, hV⟩
  rcases hex with ha | hb
  · exact factor_of_left a b ha hdet hu hv
  · exact factor_of_left b a hb (by linear_combination hdet)
      (fun i => by rw [hu i]; ring) (fun i => by rw [hv i]; ring)

private def cosetOfCoords (c : Fin 5 → F) : Fin 3 :=
  if c 3 = 1 then (if c 4 = 0 then 0 else 2) else 1

private def planeU (k : Fin 3) (i : Fin 4) : F :=
  match k with
  | 0 => qVec 3 (uIdx i)
  | 1 => qVec 4 (uIdx i)
  | 2 => qVec 3 (uIdx i) + qVec 4 (uIdx i)

private def planeV (k : Fin 3) (i : Fin 4) : F :=
  match k with
  | 0 => qVec 3 (vIdx i)
  | 1 => qVec 4 (vIdx i)
  | 2 => qVec 3 (vIdx i) + qVec 4 (vIdx i)

private theorem coset_planes_disjoint (k₁ k₂ : Fin 3) (hne : k₁ ≠ k₂)
    (d : Fin 4 → F) (hd : d ≠ 0) (s₁ t₁ s₂ t₂ : F)
    (h₁ : ∀ i : Fin 4, d i = s₁ * planeU k₁ i + t₁ * planeV k₁ i)
    (h₂ : ∀ i : Fin 4, d i = s₂ * planeU k₂ i + t₂ * planeV k₂ i) : False := by
  have heq : ∀ i : Fin 4,
      s₁ * planeU k₁ i + t₁ * planeV k₁ i = s₂ * planeU k₂ i + t₂ * planeV k₂ i :=
    fun i => (h₁ i).symm.trans (h₂ i)
  have hzero : ∀ (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
      ∀ (a b c e : F),
        (∀ i : Fin 4, a * planeU j₁ i + b * planeV j₁ i = c * planeU j₂ i + e * planeV j₂ i) →
        a = 0 ∧ b = 0 := by
    decide
  have hz := hzero k₁ k₂ hne s₁ t₁ s₂ t₂ heq
  apply hd; funext i; rw [h₁ i, hz.1, hz.2]; simp

private theorem caseA_mem_plane {r₀ w : Biv} (hr45 : r₀ 14 = 0)
    (hw : w ∈ Wsub) (hs : w ∉ Ssub) (hrw : Decomp (r₀ + w))
    {l4 l5 : F} {d : Fin 4 → F}
    (hru : ∀ i : Fin 4, r₀ (uIdx i) = l4 * d i) (hrv : ∀ i : Fin 4, r₀ (vIdx i) = l5 * d i) :
    ∃ (c : Fin 5 → F) (s t : F), w = ∑ a : Fin 5, c a • qVec a ∧ (c 3 ≠ 0 ∨ c 4 ≠ 0) ∧
      ∀ i : Fin 4, d i =
        s * (c 3 * qVec 3 (uIdx i) + c 4 * qVec 4 (uIdx i)) +
        t * (c 3 * qVec 3 (vIdx i) + c 4 * qVec 4 (vIdx i)) := by
  obtain ⟨c, hc⟩ := mem_Wsub_exists_coords hw
  have hne : c 3 ≠ 0 ∨ c 4 ≠ 0 := by
    by_contra h; push Not at h; exact hs (hc ▸ sum_to_Ssub c h.1 h.2)
  have huw : ∀ i : Fin 4, w (uIdx i) = c 3 * qVec 3 (uIdx i) + c 4 * qVec 4 (uIdx i) := by
    intro i; rw [hc]; fin_cases i <;> simp [Fin.sum_univ_five, qVec, uIdx]
  have hvw : ∀ i : Fin 4, w (vIdx i) = c 3 * qVec 3 (vIdx i) + c 4 * qVec 4 (vIdx i) := by
    intro i; rw [hc]; fin_cases i <;> simp [Fin.sum_univ_five, qVec, vIdx]
  have hrw45 : (r₀ + w) 14 = 0 := by simp [Pi.add_apply, hr45, mem_Wsub_c45 hw]
  have hrw_uv : (∃ i, (r₀ + w) (uIdx i) ≠ 0) ∨ (∃ i, (r₀ + w) (vIdx i) ≠ 0) := by
    by_contra hall; push Not at hall
    obtain ⟨i, j, hmin⟩ := exists_minor_ne_zero_of_Wsub_not_Ssub hw hs
    have hwu : ∀ k, w (uIdx k) = l4 * d k := by
      intro k
      have hk : r₀ (uIdx k) + w (uIdx k) = 0 := hall.1 k
      rw [hru k] at hk; exact (F_add_eq_zero_iff.mp hk).symm
    have hwv : ∀ k, w (vIdx k) = l5 * d k := by
      intro k
      have hk : r₀ (vIdx k) + w (vIdx k) = 0 := hall.2 k
      rw [hrv k] at hk; exact (F_add_eq_zero_iff.mp hk).symm
    apply hmin; rw [hwu i, hwu j, hwv i, hwv j]
    have h2 : (2 : F) = 0 := F_two_eq_zero
    linear_combination l4 * l5 * d i * d j * h2
  obtain ⟨m4, m5, e, _, hmu, hmv⟩ := decomp_c45_zero_factor hrw hrw45 hrw_uv
  have hwu : ∀ i : Fin 4, w (uIdx i) = l4 * d i + m4 * e i := by
    intro i
    have h := hmu i
    change r₀ (uIdx i) + w (uIdx i) = m4 * e i at h
    rw [hru i] at h
    have := congr_arg (l4 * d i + ·) h
    simpa [F_add_cancel_self] using this
  have hwv : ∀ i : Fin 4, w (vIdx i) = l5 * d i + m5 * e i := by
    intro i
    have h := hmv i
    change r₀ (vIdx i) + w (vIdx i) = m5 * e i at h
    rw [hrv i] at h
    have := congr_arg (l5 * d i + ·) h
    simpa [F_add_cancel_self] using this
  have hdet : l4 * m5 + l5 * m4 ≠ 0 := by
    intro hd0
    obtain ⟨i, j, hmin⟩ := exists_minor_ne_zero_of_Wsub_not_Ssub hw hs
    apply hmin; rw [hwu i, hwu j, hwv i, hwv j]
    have hcomm : ∀ k : Fin 4, l4 * d k + m4 * e k = d k * l4 + e k * m4 := fun k => by ring
    have hcomm2 : ∀ k : Fin 4, l5 * d k + m5 * e k = d k * l5 + e k * m5 := fun k => by ring
    rw [hcomm i, hcomm j, hcomm2 i, hcomm2 j]
    exact minor_eq_zero_of_det_zero m4 m5 l4 l5 d e (by rwa [mul_comm m4, mul_comm m5, add_comm]) i j
  have hdet1 : l4 * m5 + l5 * m4 = 1 := (F_eq_zero_or_one _).resolve_left hdet
  refine ⟨c, m5, m4, hc, hne, fun i => ?_⟩
  rw [← huw i, ← hvw i, hwu i, hwv i]
  have h2 : (2 : F) = 0 := F_two_eq_zero
  have : ∀ (x y z w a b : F), x * w + y * z = 1 → a = w * (x * a + z * b) + z * (y * a + w * b) := by decide
  exact this l4 l5 m4 m5 (d i) (e i) hdet1

private theorem caseA_impossible {r₀ w₁ w₂ : Biv} (hr : Decomp r₀) (hr45 : r₀ 14 = 0)
    (hw₁ : w₁ ∈ Wsub) (hs₁ : w₁ ∉ Ssub) (hrw₁ : Decomp (r₀ + w₁))
    (hw₂ : w₂ ∈ Wsub) (hs₂ : w₂ ∉ Ssub) (hrw₂ : Decomp (r₀ + w₂))
    (hdiff : w₁ + w₂ ∉ Ssub) : False := by
  have hr_uv : (∃ i, r₀ (uIdx i) ≠ 0) ∨ (∃ i, r₀ (vIdx i) ≠ 0) := by
    by_contra hall; push Not at hall
    obtain ⟨i, j, hmin⟩ := exists_minor_ne_zero_of_Wsub_not_Ssub hw₁ hs₁
    have h45 : (r₀ + w₁) 14 = 0 := by simp [Pi.add_apply, hr45, mem_Wsub_c45 hw₁]
    have h := decomp_minor_eq_zero hrw₁ h45 i j
    simp [Pi.add_apply, hall.1, hall.2] at h
    exact hmin h
  obtain ⟨l4, l5, d, hdne, hru, hrv⟩ := decomp_c45_zero_factor hr hr45 hr_uv
  obtain ⟨c₁, s₁, t₁, hc₁, hne₁, hp₁⟩ := caseA_mem_plane hr45 hw₁ hs₁ hrw₁ hru hrv
  obtain ⟨c₂, s₂, t₂, hc₂, hne₂, hp₂⟩ := caseA_mem_plane hr45 hw₂ hs₂ hrw₂ hru hrv
  have hcos_ne : cosetOfCoords c₁ ≠ cosetOfCoords c₂ := by
    intro heq
    apply hdiff; rw [hc₁, hc₂]
    have h34 : c₁ 3 = c₂ 3 ∧ c₁ 4 = c₂ 4 := by
      unfold cosetOfCoords at heq
      rcases F_eq_zero_or_one (c₁ 3) with a1 | a1 <;>
        rcases F_eq_zero_or_one (c₁ 4) with b1 | b1 <;>
        rcases F_eq_zero_or_one (c₂ 3) with a2 | a2 <;>
        rcases F_eq_zero_or_one (c₂ 4) with b2 | b2 <;> simp_all
    have hsum : ∑ a : Fin 5, c₁ a • qVec a + ∑ a : Fin 5, c₂ a • qVec a =
        ∑ a : Fin 5, (c₁ a + c₂ a) • qVec a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => (add_smul ..).symm
    rw [hsum]
    exact sum_to_Ssub (fun a => c₁ a + c₂ a) (by rw [h34.1, F_add_self]) (by rw [h34.2, F_add_self])
  have hmatchU : ∀ (c : Fin 5 → F), (c 3 ≠ 0 ∨ c 4 ≠ 0) → ∀ i : Fin 4,
      c 3 * qVec 3 (uIdx i) + c 4 * qVec 4 (uIdx i) = planeU (cosetOfCoords c) i := by
    intro c hc i; unfold cosetOfCoords planeU
    rcases F_eq_zero_or_one (c 3) with h3 | h3 <;>
      rcases F_eq_zero_or_one (c 4) with h4 | h4
    · rcases hc with h | h; exact absurd h3 h; exact absurd h4 h
    · simp [h3, h4]
    · simp [h3, h4]
    · simp [h3, h4]
  have hmatchV : ∀ (c : Fin 5 → F), (c 3 ≠ 0 ∨ c 4 ≠ 0) → ∀ i : Fin 4,
      c 3 * qVec 3 (vIdx i) + c 4 * qVec 4 (vIdx i) = planeV (cosetOfCoords c) i := by
    intro c hc i; unfold cosetOfCoords planeV
    rcases F_eq_zero_or_one (c 3) with h3 | h3 <;>
      rcases F_eq_zero_or_one (c 4) with h4 | h4
    · rcases hc with h | h; exact absurd h3 h; exact absurd h4 h
    · simp [h3, h4]
    · simp [h3, h4]
    · simp [h3, h4]
  exact coset_planes_disjoint (cosetOfCoords c₁) (cosetOfCoords c₂) hcos_ne d hdne s₁ t₁ s₂ t₂
    (fun i => by rw [hp₁ i, hmatchU c₁ hne₁ i, hmatchV c₁ hne₁ i])
    (fun i => by rw [hp₂ i, hmatchU c₂ hne₂ i, hmatchV c₂ hne₂ i])

private theorem decomp_c45_one_normal {r : Biv} (hd : Decomp r) (h45 : r 14 = 1) :
    ∃ a b : Fin 4 → F,
      r = wedge (Fin.append a ![1, 0]) (Fin.append b ![0, 1]) := by
  obtain ⟨p, q, rfl⟩ := hd
  have hdet : p 4 * q 5 + p 5 * q 4 = 1 := by simpa [wedge, pairOfIdx] using h45
  let p' : Fin 6 → F := fun i => q 5 * p i + p 5 * q i
  let q' : Fin 6 → F := fun i => q 4 * p i + p 4 * q i
  have hwedge : wedge p q = wedge p' q' := by
    funext k
    simp only [wedge, p', q']
    have h : ∀ (p4 p5 q4 q5 a1 a2 b1 b2 : F), p4 * q5 + p5 * q4 = 1 →
        a1 * b2 + a2 * b1 = (q5 * a1 + p5 * b1) * (q4 * a2 + p4 * b2) +
          (q5 * a2 + p5 * b2) * (q4 * a1 + p4 * b1) := by decide
    exact h (p 4) (p 5) (q 4) (q 5) _ _ _ _ hdet
  have hp4 : p' 4 = 1 := by
    have h : ∀ (a b c d : F), a * d + b * c = 1 → d * a + b * c = 1 := by decide
    exact h _ _ _ _ hdet
  have hp5 : p' 5 = 0 := by
    have h : ∀ (a b : F), b * a + a * b = 0 := by decide
    exact h _ _
  have hq4 : q' 4 = 0 := by
    have h : ∀ (a b : F), b * a + a * b = 0 := by decide
    exact h _ _
  have hq5 : q' 5 = 1 := by
    have h : ∀ (a b c d : F), a * d + b * c = 1 → c * b + a * d = 1 := by decide
    exact h _ _ _ _ hdet
  refine ⟨fun i => p' (to6 i), fun i => q' (to6 i), ?_⟩
  rw [hwedge]
  have hp_eq : p' = Fin.append (fun i : Fin 4 => p' (to6 i)) ![1, 0] := by
    funext i; fin_cases i <;> simp [Fin.append, Fin.addCases, to6, hp4, hp5]
  have hq_eq : q' = Fin.append (fun i : Fin 4 => q' (to6 i)) ![0, 1] := by
    funext i; fin_cases i <;> simp [Fin.append, Fin.addCases, to6, hq4, hq5]
  congr 1

private def phi (ω : Biv) : F := ω 0 + ω 1 + ω 3 + ω 5
private def psi (ω : Biv) : F := ω 1 + ω 2 + ω 3

private theorem phi_wedge_normal (a b : Fin 4 → F) :
    phi (wedge (Fin.append a ![1, 0]) (Fin.append b ![0, 1])) =
      (a 0 * b 1 + a 1 * b 0) + (a 0 * b 2 + a 2 * b 0) +
      (a 1 * b 2 + a 2 * b 1) + (a 2 * b 3 + a 3 * b 2) := rfl

private theorem psi_wedge_normal (a b : Fin 4 → F) :
    psi (wedge (Fin.append a ![1, 0]) (Fin.append b ![0, 1])) =
      (a 0 * b 2 + a 2 * b 0) + (a 0 * b 3 + a 3 * b 0) + (a 1 * b 2 + a 2 * b 1) := rfl

private theorem caseB_constraints {a b : Fin 4 → F} {w : Biv}
    (hw : w ∈ Wsub) (hs : w ∉ Ssub)
    (hrw : Decomp (wedge (Fin.append a ![1, 0]) (Fin.append b ![0, 1]) + w)) :
    let A := a 0 + a 3 + b 0
    let B := a 1 + a 2 + a 3 + b 0 + b 2
    let D := a 0 + a 1 + a 2 + b 2
    ∃ c : Fin 5 → F, w = ∑ k : Fin 5, c k • qVec k ∧ (c 3 ≠ 0 ∨ c 4 ≠ 0) ∧
      ((c 3 = 1 ∧ c 4 = 0 ∧ A = 0 ∧ B = 1) ∨
       (c 3 = 0 ∧ c 4 = 1 ∧ D = 0 ∧ A = 0) ∨
       (c 3 = 1 ∧ c 4 = 1 ∧ B = 0 ∧ D = 1)) := by
  have hr45 : wedge (Fin.append a ![1, 0]) (Fin.append b ![0, 1]) 14 = 1 := by
    simp [wedge, pairOfIdx, Fin.append, Fin.addCases]
  have hrw45 : (wedge (Fin.append a ![1, 0]) (Fin.append b ![0, 1]) + w) 14 = 1 := by
    simp [Pi.add_apply, hr45, mem_Wsub_c45 hw]
  obtain ⟨a', b', hab'⟩ := decomp_c45_one_normal hrw hrw45
  have hb' : ∀ i : Fin 4, b' i = b i + w (uIdx i) := by
    intro i
    have := congr_fun hab' (uIdx i)
    fin_cases i <;>
      simpa [Pi.add_apply, wedge, pairOfIdx, uIdx, Fin.append, Fin.addCases] using this.symm
  have ha' : ∀ i : Fin 4, a' i = a i + w (vIdx i) := by
    intro i
    have := congr_fun hab' (vIdx i)
    fin_cases i <;>
      simpa [Pi.add_apply, wedge, pairOfIdx, vIdx, Fin.append, Fin.addCases] using this.symm
  have hphi_eq : phi (wedge (Fin.append a' ![1, 0]) (Fin.append b' ![0, 1])) =
      phi (wedge (Fin.append a ![1, 0]) (Fin.append b ![0, 1])) + phi w := by
    rw [← hab']; simp [phi, Pi.add_apply]; ring
  have hpsi_eq : psi (wedge (Fin.append a' ![1, 0]) (Fin.append b' ![0, 1])) =
      psi (wedge (Fin.append a ![1, 0]) (Fin.append b ![0, 1])) + psi w := by
    rw [← hab']; simp [psi, Pi.add_apply]; ring
  rw [phi_wedge_normal, phi_wedge_normal] at hphi_eq
  rw [psi_wedge_normal, psi_wedge_normal] at hpsi_eq
  simp only [ha', hb'] at hphi_eq hpsi_eq
  obtain ⟨c, hc⟩ := mem_Wsub_exists_coords hw
  have hne : c 3 ≠ 0 ∨ c 4 ≠ 0 := by
    by_contra h; push Not at h; exact hs (hc ▸ sum_to_Ssub c h.1 h.2)
  have hu : ∀ i : Fin 4, w (uIdx i) = c 3 * qVec 3 (uIdx i) + c 4 * qVec 4 (uIdx i) := by
    intro i; rw [hc]; fin_cases i <;> simp [Fin.sum_univ_five, qVec, uIdx]
  have hv : ∀ i : Fin 4, w (vIdx i) = c 3 * qVec 3 (vIdx i) + c 4 * qVec 4 (vIdx i) := by
    intro i; rw [hc]; fin_cases i <;> simp [Fin.sum_univ_five, qVec, vIdx]
  have hphi_w : phi w = c 3 := by
    rw [hc]; simp [phi, Fin.sum_univ_five, qVec]
    have h : ∀ (c0 c1 c2 c3 c4 : F),
        (c0 + c2) + (c0 + c1 + c2 + c3 + c4) + (c2 + c3 + c4) + (c1 + c2 + c3) = c3 := by decide
    have := h (c 0) (c 1) (c 2) (c 3) (c 4); ring_nf at this ⊢; exact this
  have hpsi_w : psi w = c 3 + c 4 := by
    rw [hc]; simp [psi, Fin.sum_univ_five, qVec]
    have h : ∀ (c0 c1 c2 c3 c4 : F),
        (c0 + c1 + c2 + c3 + c4) + (c0 + c1 + c3 + c4) + (c2 + c3 + c4) = c3 + c4 := by decide
    have := h (c 0) (c 1) (c 2) (c 3) (c 4); ring_nf at this ⊢; exact this
  simp only [hu, hv, hphi_w, hpsi_w] at hphi_eq hpsi_eq
  have h2 : (2 : F) = 0 := F_two_eq_zero
  refine ⟨c, hc, hne, ?_⟩
  have h3f : (3 : F) = 1 := by decide
  have h4f : (4 : F) = 0 := by decide
  have h5f : (5 : F) = 1 := by decide
  have h6f : (6 : F) = 0 := by decide
  have h7f : (7 : F) = 1 := by decide
  have toZero : ∀ (x y : F), x = y → x + y = 0 := fun x y h => by rw [h, F_add_self]
  have addOneZero : ∀ (z : F), 1 + z = 0 → z = 1 := by decide
  rcases F_eq_zero_or_one (c 3) with h3 | h3 <;> rcases F_eq_zero_or_one (c 4) with h4c | h4c
  · rcases hne with h | h
    · exact absurd h3 h
    · exact absurd h4c h
  · right; left; refine ⟨h3, h4c, ?_, ?_⟩
    · simp only [h3, h4c, qVec, uIdx, vIdx, Matrix.cons_val, one_mul, zero_mul, add_zero] at hphi_eq
      have h0 := toZero _ _ hphi_eq
      ring_nf at h0; simp only [h2, h3f, mul_zero, mul_one, add_zero] at h0
      rw [← h0]; ring
    · simp only [h3, h4c, qVec, uIdx, vIdx, Matrix.cons_val, one_mul, zero_mul, add_zero] at hpsi_eq
      have h0 := toZero _ _ hpsi_eq
      ring_nf at h0; simp only [h2, mul_zero, add_zero] at h0
      rw [← h0]; ring
  · left; refine ⟨h3, h4c, ?_, ?_⟩
    · simp only [h3, h4c, qVec, uIdx, vIdx, Matrix.cons_val, one_mul, zero_mul, add_zero] at hphi_eq
      have h0 := toZero _ _ hphi_eq
      ring_nf at h0; simp only [h2, h4f, mul_zero, add_zero, zero_add] at h0
      rw [← h0]; ring
    · simp only [h3, h4c, qVec, uIdx, vIdx, Matrix.cons_val, one_mul, zero_mul, add_zero] at hpsi_eq
      have h0 := toZero _ _ hpsi_eq
      ring_nf at h0; simp only [h2, h3f, mul_zero, add_zero] at h0
      apply addOneZero
      rw [← h0]; ring
  · right; right; refine ⟨h3, h4c, ?_, ?_⟩
    · simp only [h3, h4c, qVec, uIdx, vIdx, Matrix.cons_val, one_mul, add_zero, zero_add] at hphi_eq
      have h0 := toZero _ _ hphi_eq
      ring_nf at h0; simp only [h2, h3f, h5f, h6f, mul_zero, mul_one, add_zero, zero_add] at h0
      rw [← h0]; ring
    · simp only [h3, h4c, qVec, uIdx, vIdx, Matrix.cons_val, one_mul, add_zero, zero_add] at hpsi_eq
      have h0 := toZero _ _ hpsi_eq
      ring_nf at h0; simp only [h2, h3f, h7f, mul_zero, mul_one, add_zero] at h0
      apply addOneZero
      rw [← h0]; ring

private theorem caseB_impossible {r₀ w₁ w₂ : Biv} (hr : Decomp r₀) (hr45 : r₀ 14 = 1)
    (hw₁ : w₁ ∈ Wsub) (hs₁ : w₁ ∉ Ssub) (hrw₁ : Decomp (r₀ + w₁))
    (hw₂ : w₂ ∈ Wsub) (hs₂ : w₂ ∉ Ssub) (hrw₂ : Decomp (r₀ + w₂))
    (hdiff : w₁ + w₂ ∉ Ssub) : False := by
  obtain ⟨a, b, rfl⟩ := decomp_c45_one_normal hr hr45
  obtain ⟨c₁, hc₁, _, h1⟩ := caseB_constraints hw₁ hs₁ hrw₁
  obtain ⟨c₂, hc₂, _, h2⟩ := caseB_constraints hw₂ hs₂ hrw₂
  have hnot_same : ¬ (c₁ 3 = c₂ 3 ∧ c₁ 4 = c₂ 4) := by
    rintro ⟨h3, h4⟩
    apply hdiff; rw [hc₁, hc₂]
    have hsum : ∑ k : Fin 5, c₁ k • qVec k + ∑ k : Fin 5, c₂ k • qVec k =
        ∑ k : Fin 5, (c₁ k + c₂ k) • qVec k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => (add_smul ..).symm
    rw [hsum]
    exact sum_to_Ssub (fun k => c₁ k + c₂ k) (by rw [h3, F_add_self]) (by rw [h4, F_add_self])
  set A := a 0 + a 3 + b 0
  set B := a 1 + a 2 + a 3 + b 0 + b 2
  set D := a 0 + a 1 + a 2 + b 2
  have hABD : A + B = D := by
    dsimp [A, B, D]
    have hf2 : (2 : F) = 0 := F_two_eq_zero
    ring_nf; simp [hf2]
  rcases h1 with ⟨p1, p2, hA1, hB1⟩ | ⟨p1, p2, hD1, hA1⟩ | ⟨p1, p2, hB1, hD1⟩ <;>
    rcases h2 with ⟨q1, q2, hA2, hB2⟩ | ⟨q1, q2, hD2, hA2⟩ | ⟨q1, q2, hB2, hD2⟩
  · exact hnot_same ⟨p1.trans q1.symm, p2.trans q2.symm⟩
  · rw [hA1, hB1, hD2] at hABD; exact absurd hABD (by decide)
  · rw [hB1] at hB2; exact absurd hB2 (by decide)
  · rw [hA2, hB2, hD1] at hABD; exact absurd hABD (by decide)
  · exact hnot_same ⟨p1.trans q1.symm, p2.trans q2.symm⟩
  · rw [hD1] at hD2; exact absurd hD2 (by decide)
  · rw [hB1] at hB2; exact absurd hB2 (by decide)
  · rw [hD1] at hD2; exact absurd hD2 (by decide)
  · exact hnot_same ⟨p1.trans q1.symm, p2.trans q2.symm⟩

private theorem no_decomp_two_cosets {r₀ w₁ w₂ : Biv} (hr : Decomp r₀)
    (hw₁ : w₁ ∈ Wsub) (hs₁ : w₁ ∉ Ssub) (hrw₁ : Decomp (r₀ + w₁))
    (hw₂ : w₂ ∈ Wsub) (hs₂ : w₂ ∉ Ssub) (hrw₂ : Decomp (r₀ + w₂))
    (hdiff : w₁ + w₂ ∉ Ssub) : False := by
  rcases F_eq_zero_or_one (r₀ 14) with h0 | h1
  · exact caseA_impossible hr h0 hw₁ hs₁ hrw₁ hw₂ hs₂ hrw₂ hdiff
  · exact caseB_impossible hr h1 hw₁ hs₁ hrw₁ hw₂ hs₂ hrw₂ hdiff

private theorem finrank_sup_le_biv (U V : Submodule F Biv) :
    Module.finrank F (U ⊔ V : Submodule F Biv) ≤ Module.finrank F U + Module.finrank F V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

private theorem finrank_lt_of_lt_biv {U V : Submodule F Biv} (hlt : U < V) :
    Module.finrank F U < Module.finrank F V :=
  Submodule.finrank_lt_finrank_of_lt hlt

public theorem seven_le_size_of_isQuadratic (C : Circuit (Fin 6) (Fin 5))
    (hC : C.IsQuadratic) (hcomp : Computes C Qmap) : 7 ≤ C.size := by
  by_contra hlt
  have hle : C.size ≤ 6 := by omega
  let r : Fin C.size → Biv := fun k => quadBiv (fun x => C.gateVal x k)
  have hDecomp : ∀ k : Fin C.size, Decomp (r k) := by
    intro k
    refine ⟨(C.left k).lin, (C.right k).lin, ?_⟩
    funext idx
    have hG : (fun x => C.gateVal x k) =
        (fun x => ((C.left k).const + ∑ i, (C.left k).lin i * x i) *
                  ((C.right k).const + ∑ i, (C.right k).lin i * x i)) :=
      funext fun x => C.gateVal_of_isQuadratic hC x k
    have haff0 : ∀ (c : F) (l : Fin 6 → F) (i j : Fin 6),
        quadCoef (fun x => c + ∑ m, l m * x m) i j = 0 := by
      intro c l i j
      rw [quadCoef_add, quadCoef_const, zero_add, quadCoef_lin_sum]
      simp [quadCoef_coord]
    have hlin : ∀ (c : F) (l : Fin 6 → F) (i : Fin 6),
        linCoef (fun x => c + ∑ m, l m * x m) i = l i := by
      intro c l i
      rw [linCoef_add, linCoef_const, zero_add, linCoef_sum]
      have : ∀ m : Fin 6, linCoef (fun x => l m * x m) i = if i = m then l m else 0 := by
        intro m; rw [linCoef_smul, linCoef_coord]; split_ifs <;> simp
      simp [this]
    simp only [r, quadBiv, hG, wedge]
    rw [quadCoef_mul_of_zero (haff0 _ _ _ _) (haff0 _ _ _ _), hlin, hlin, hlin, hlin]
  set X := Submodule.span F (Set.range r)
  have hWX : Wsub ≤ X := Wsub_le_gateSpan hcomp
  have hfinX_le : Module.finrank F X ≤ C.size := finrank_span_range_le r
  have hfinW : Module.finrank F Wsub = 5 := finrank_Wsub
  have hX_ne_W : Wsub ≠ X := by
    intro hEq
    have hWS : Wsub ≤ Ssub := by
      rw [hEq]
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact decomp_inter_Wsub_le_Ssub (hEq ▸ Submodule.subset_span ⟨k, rfl⟩) (hDecomp k)
    have := Submodule.finrank_mono hWS
    rw [finrank_Wsub, finrank_Ssub] at this; omega
  have hfinX_gt : 5 < Module.finrank F X := by
    by_contra h
    have hEq : Module.finrank F Wsub = Module.finrank F X := by
      have := Submodule.finrank_mono hWX; omega
    exact hX_ne_W (eq_of_le_of_finrank_eq_biv hWX hEq)
  have hfinX : Module.finrank F X = 6 := by omega
  have hNotAllW : ∃ k₀ : Fin C.size, r k₀ ∉ Wsub := by
    by_contra hall; push Not at hall
    exact hX_ne_W (le_antisymm hWX (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hall k)))
  obtain ⟨k₀, hk₀⟩ := hNotAllW
  let r₀ : Biv := r k₀
  have hr₀_decomp : Decomp r₀ := hDecomp k₀
  have hX_eq : Wsub ⊔ Submodule.span F {r₀} = X := by
    have hle' : Wsub ⊔ Submodule.span F {r₀} ≤ X :=
      sup_le hWX (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨k₀, rfl⟩)))
    have hlt' : Wsub < Wsub ⊔ Submodule.span F {r₀} :=
      lt_of_le_of_ne le_sup_left
        (fun heq => hk₀ (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self r₀)))
    have hfin_gt := finrank_lt_of_lt_biv hlt'
    have hfin_le := Submodule.finrank_mono hle'
    exact eq_of_le_of_finrank_eq_biv hle' (by omega)
  have hDecompSplit : ∀ k : Fin C.size, r k ∈ Ssub ∨ ∃ w ∈ Wsub, r k = r₀ + w := by
    intro k
    have hkX : r k ∈ Wsub ⊔ Submodule.span F {r₀} := by rw [hX_eq]; exact Submodule.subset_span ⟨k, rfl⟩
    rw [Submodule.mem_sup] at hkX
    obtain ⟨w, hw, z, hz, hsum⟩ := hkX
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨ε, rfl⟩ := hz
    rcases F_eq_zero_or_one ε with rfl | rfl
    · left
      have heq : r k = w := by simpa using hsum.symm
      rw [heq]; exact decomp_inter_Wsub_le_Ssub hw (heq ▸ hDecomp k)
    · right
      exact ⟨w, hw, by simpa [add_comm] using hsum.symm⟩
  have hExistsW₁ : ∃ k₁ : Fin C.size, ∃ w₁ ∈ Wsub, w₁ ∉ Ssub ∧ r k₁ = r₀ + w₁ := by
    by_contra hall; push Not at hall
    have hX_le : X ≤ Ssub ⊔ Submodule.span F {r₀} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      rcases hDecompSplit k with hS | ⟨w, hw, hrw⟩
      · exact Submodule.mem_sup_left hS
      · have hwS : w ∈ Ssub := by by_contra hns; exact hall k w hw hns hrw
        rw [hrw]
        exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self r₀))
          (Submodule.mem_sup_left hwS)
    have hfin_le := Submodule.finrank_mono hX_le
    have hsup := finrank_sup_le_biv Ssub (Submodule.span F {r₀})
    have hspan1 : Module.finrank F (F ∙ r₀) ≤ 1 := by
      by_cases h : r₀ = 0
      · rw [h, Submodule.span_zero_singleton]; simp
      · exact (finrank_span_singleton h).le
    have hS3 := finrank_Ssub
    omega
  obtain ⟨k₁, w₁, hw₁, hs₁, hrk₁⟩ := hExistsW₁
  have hExistsW₂ : ∃ k₂ : Fin C.size, ∃ w₂ ∈ Wsub, w₂ ∉ Ssub ∧ w₁ + w₂ ∉ Ssub ∧ r k₂ = r₀ + w₂ := by
    by_contra hall; push Not at hall
    have hX_le : X ≤ (Ssub ⊔ Submodule.span F {r₀}) ⊔ Submodule.span F {r₀ + w₁} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      rcases hDecompSplit k with hS | ⟨w, hw, hrw⟩
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hS)
      · by_cases hwS : w ∈ Ssub
        · rw [hrw]
          exact Submodule.mem_sup_left
            (Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self r₀))
              (Submodule.mem_sup_left hwS))
        · have hsumS : w₁ + w ∈ Ssub := by
            by_contra hns; exact hall k w hw hwS hns hrw
          have heq : r k = (w₁ + w) + (r₀ + w₁) := by
            rw [hrw]; funext idx; simp only [Pi.add_apply]
            have h : ∀ (x y z : F), z + y = (x + y) + (z + x) := by decide
            exact h (w₁ idx) (w idx) (r₀ idx)
          rw [heq]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.mem_sup_left hsumS))
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hfin_le := Submodule.finrank_mono hX_le
    have hsup1 := finrank_sup_le_biv (Ssub ⊔ Submodule.span F {r₀}) (Submodule.span F {r₀ + w₁})
    have hsup2 := finrank_sup_le_biv Ssub (Submodule.span F {r₀})
    have hspan1 : Module.finrank F (F ∙ r₀) ≤ 1 := by
      by_cases h : r₀ = 0
      · rw [h, Submodule.span_zero_singleton]; simp
      · exact (finrank_span_singleton h).le
    have hspan2 : Module.finrank F (F ∙ (r₀ + w₁)) ≤ 1 := by
      by_cases h : r₀ + w₁ = 0
      · rw [h, Submodule.span_zero_singleton]; simp
      · exact (finrank_span_singleton h).le
    have hS3 := finrank_Ssub
    omega
  obtain ⟨k₂, w₂, hw₂, hs₂, hdiff, hrk₂⟩ := hExistsW₂
  exact no_decomp_two_cosets hr₀_decomp hw₁ hs₁ (hrk₁ ▸ hDecomp k₁) hw₂ hs₂ (hrk₂ ▸ hDecomp k₂) hdiff

end TruthMines.Results.MultiplicativeComplexity
