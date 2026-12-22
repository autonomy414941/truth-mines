module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronFunction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronQuasiParallelogram
import TruthMines.Core.NumberTheory.Arith.Place.Approx
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The quasi-parallelogram characterization of local Néron functions

Silverman's alternative clause C.18.1(iii′) can replace duplication in the
characterization. The difference is bounded after its pole terms cancel.
Its quasi-parallelogram law forces a constant second difference along a
suitable sequence. Boundedness of that sequence gives uniqueness.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology WeierstrassCurve TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open LocalReduction

private theorem abs_sub_bound (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem eq_zero_of_second_diff_bounded (a : ℕ → ℝ) {c : ℝ}
    (hB : ∃ B : ℝ, ∀ n, |a n| ≤ B)
    (hStep : ∀ n, a (n + 2) - 2 * a (n + 1) + a n = c) : c = 0 := by
  obtain ⟨B, hB⟩ := hB
  have hi (n : ℕ) : a (n + 1) - a n = a 1 - a 0 + (n : ℝ) * c := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      simp only [Nat.cast_succ]
      have h := hStep n
      change a (n + 2) - a (n + 1) = a 1 - a 0 + ((n : ℝ) + 1) * c
      linarith
  have hLarge (n : ℕ) : (n : ℝ) * |c| ≤ 4 * B := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n), ← abs_mul]
    have hEq : (n : ℝ) * c = (a (n + 1) - a n) - (a 1 - a 0) := by linarith [hi n]
    rw [hEq]
    exact (abs_sub_bound _ _).trans (by
      linarith [abs_sub_bound (a (n + 1)) (a n), abs_sub_bound (a 1) (a 0),
        hB (n + 1), hB n, hB 1, hB 0])
  by_contra hc
  have hp : 0 < |c| := abs_pos.mpr hc
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * B / |c|)
  exact (hLarge n).not_gt ((div_lt_iff₀ hp).mp hn)

private theorem eq_zero_of_bounded_off_zero_parallelogram {G : Type*} [AddCommGroup G] [Infinite G]
    (d : G → ℝ) (hB : ∃ B : ℝ, ∀ P, |d P| ≤ B)
    (hRule : ∀ P Q : G, P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 → P - Q ≠ 0 →
      d (P + Q) + d (P - Q) = 2 * d P + 2 * d Q)
    {P : G} (hP : P ≠ 0) : d P = 0 := by
  obtain ⟨B, hB⟩ := hB
  have hSucc (n : ℕ) : (n + 1 : ℕ) • P = n • P + P := by rw [add_nsmul, one_nsmul]
  by_cases ht : ∃ m : ℕ, 0 < m ∧ m • P = 0
  · obtain ⟨m, hm, hKill⟩ := ht
    obtain ⟨Q, hQ⟩ := (Set.finite_range (fun i : Fin m ↦ -(i.val • P))).exists_notMem
    have hn (n : ℕ) : (n % m) • P = n • P := by
      calc
        (n % m) • P = (n % m) • P + (n / m) • (m • P) := by simp [hKill]
        _ = n • P := by rw [← mul_nsmul, ← add_nsmul, Nat.mod_add_div]
    have hNZ (n : ℕ) : Q + n • P ≠ 0 := by
      intro he
      have hEq : Q = -(n • P) := by
        calc
          Q = (Q + n • P) - n • P := by abel
          _ = _ := by rw [he, zero_sub]
      apply hQ
      refine ⟨⟨n % m, Nat.mod_lt n hm⟩, ?_⟩
      exact (congrArg Neg.neg (hn n)).trans hEq.symm
    let a (n : ℕ) := d (Q + n • P)
    have hs (n : ℕ) : a (n + 2) - 2 * a (n + 1) + a n = 2 * d P := by
      have hp : (Q + (n + 1) • P) + P = Q + (n + 2) • P := by rw [hSucc (n + 1), add_assoc]
      have hm' : (Q + (n + 1) • P) - P = Q + n • P := by rw [hSucc n, ← add_assoc, add_sub_cancel_right]
      have h := hRule (Q + (n + 1) • P) P (hNZ _) hP (hp.symm ▸ hNZ _) (hm'.symm ▸ hNZ _)
      rw [hp, hm'] at h
      unfold a
      linarith
    have h := eq_zero_of_second_diff_bounded a ⟨B, fun _ ↦ hB _⟩ hs
    linarith
  · let a (n : ℕ) := d ((n + 1) • P)
    have hNZ (n : ℕ) : (n + 1) • P ≠ 0 :=
      fun he ↦ ht ⟨n + 1, Nat.zero_lt_succ n, he⟩
    have hs (n : ℕ) : a (n + 2) - 2 * a (n + 1) + a n = 2 * d P := by
      have hp : (n + 2) • P + P = (n + 3) • P := (hSucc (n + 2)).symm
      have hm : (n + 2) • P - P = (n + 1) • P := by rw [hSucc (n + 1), add_sub_cancel_right]
      have h := hRule ((n + 2) • P) P (hNZ (n + 1)) hP (hp.symm ▸ hNZ (n + 2)) (hm.symm ▸ hNZ n)
      rw [hp, hm] at h
      unfold a
      change d ((n + 3) • P) - 2 * d ((n + 2) • P) + d ((n + 1) • P) = 2 * d P
      linarith
    have h := eq_zero_of_second_diff_bounded a ⟨B, fun _ ↦ hB _⟩ hs
    linarith


section Normed

variable {F : Type*} [NormedField F] (W : WeierstrassCurve F) [W.IsElliptic]
local notation "G" => W.toAffine.Point

/-- The two regularity clauses and the alternative quasi-parallelogram
clause of Silverman C.18.1, on actual local points. -/
def IsLocalNeronQuasiFunction (f : {P : G // P ≠ 0} → ℝ) : Prop :=
  letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
  Continuous f ∧
  (∃ c : ℝ, Tendsto (fun P : {P : G // P ≠ 0} ↦ f P - (1 / 2 : ℝ) * Real.log ‖P.val.xRep 0‖)
    (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)) (𝓝 c)) ∧
  ∀ (P Q : G) (hP : P ≠ 0) (hQ : Q ≠ 0) (hAdd : P + Q ≠ 0) (hSub : P - Q ≠ 0),
    f ⟨P + Q, hAdd⟩ + f ⟨P - Q, hSub⟩ =
      2 * f ⟨P, hP⟩ + 2 * f ⟨Q, hQ⟩ - Real.log ‖P.xRep 0 - Q.xRep 0‖ + Real.log ‖W.Δ‖ / 6

end Normed

section Proper

variable {F : Type*} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  (W : WeierstrassCurve F) [W.IsElliptic]
local notation "G" => W.toAffine.Point

local instance : TopologicalSpace G := nativePointAffineCompactificationTopology W

private theorem infinite_local_point_group : Infinite G := by
  let e := nativePointAffineCompactificationHomeomorph W
  let : T1Space G := e.isEmbedding.t1Space
  refine ⟨?_⟩
  intro hFin
  let : Finite G := hFin
  let S : Set G := {P : G | (2 : ℕ) • P ≠ 0}
  have hS : IsClosed S := (Set.toFinite S).isClosed
  have hDense : closure S = Set.univ := (nativePoint_nonTwoTorsion_dense W).closure_eq
  rw [hS.closure_eq] at hDense
  have h₀ : (0 : G) ∈ S := by rw [hDense]; trivial
  exact h₀ (nsmul_zero _)

private theorem localNeronQuasiFunction_eq {f g : {P : G // P ≠ 0} → ℝ}
    (hf : IsLocalNeronQuasiFunction W f) (hg : IsLocalNeronQuasiFunction W g) : f = g := by
  let : Infinite G := infinite_local_point_group W
  let : CompactSpace G := nativePointAffineCompactification_compactSpace W
  unfold IsLocalNeronQuasiFunction at hf hg
  obtain ⟨hfC, ⟨cf, hfLim⟩, hfRule⟩ := hf
  obtain ⟨hgC, ⟨cg, hgLim⟩, hgRule⟩ := hg
  obtain ⟨d, hCont, hd⟩ := exists_continuous_localNeronDifference W hfC hgC hfLim hgLim
  obtain ⟨B, hB⟩ := (isCompact_range hCont.abs).bddAbove
  have hBound : ∃ B : ℝ, ∀ P, |d P| ≤ B := ⟨B, fun P ↦ hB (mem_range_self P)⟩
  have hRule (P Q : G) (hP : P ≠ 0) (hQ : Q ≠ 0) (hAdd : P + Q ≠ 0) (hSub : P - Q ≠ 0) :
      d (P + Q) + d (P - Q) = 2 * d P + 2 * d Q := by
    have hP' : d P = f ⟨P, hP⟩ - g ⟨P, hP⟩ := hd ⟨P, hP⟩
    have hQ' : d Q = f ⟨Q, hQ⟩ - g ⟨Q, hQ⟩ := hd ⟨Q, hQ⟩
    have hAdd' : d (P + Q) = f ⟨P + Q, hAdd⟩ - g ⟨P + Q, hAdd⟩ := hd ⟨P + Q, hAdd⟩
    have hSub' : d (P - Q) = f ⟨P - Q, hSub⟩ - g ⟨P - Q, hSub⟩ := hd ⟨P - Q, hSub⟩
    rw [hP', hQ', hAdd', hSub']
    linarith only [hfRule P Q hP hQ hAdd hSub, hgRule P Q hP hQ hAdd hSub]
  funext P
  exact sub_eq_zero.mp ((hd P).symm.trans
    (eq_zero_of_bounded_off_zero_parallelogram d hBound hRule P.property))

/-- The ordinary local regularity and the exact quasi-parallelogram law
characterize the existing normalized local height. -/
theorem isLocalNeronQuasiFunction_iff_eq_localNeronHeight (f : {P : G // P ≠ 0} → ℝ) :
    IsLocalNeronQuasiFunction W f ↔ f = localNeronHeight (NormedField.toAbsoluteValue F) W := by
  have hCanonical :
      IsLocalNeronQuasiFunction W (localNeronHeight (NormedField.toAbsoluteValue F) W) := by
    refine ⟨localNeronHeight_continuous W, ⟨_, localNeronHeight_logarithmic_remainder W⟩, ?_⟩
    intro P Q hP hQ hAdd hSub
    exact localNeronHeight_quasiParallelogram (NormedField.toAbsoluteValue F) W P Q hP hQ hAdd hSub
  exact ⟨fun hf ↦ localNeronQuasiFunction_eq W hf hCanonical, fun hf ↦ hf.symm ▸ hCanonical⟩

/-- In the local Néron characterization, Silverman's quasi-parallelogram
clause can replace the duplication clause without changing the predicate. -/
theorem isLocalNeronQuasiFunction_iff_isLocalNeronFunction (f : {P : G // P ≠ 0} → ℝ) :
    IsLocalNeronQuasiFunction W f ↔ IsLocalNeronFunction W f :=
  (isLocalNeronQuasiFunction_iff_eq_localNeronHeight W f).trans
    (isLocalNeronFunction_iff_eq_localNeronHeight W f).symm

end Proper

section AllCompletions

variable {K : Type*} [Field K] [NumberField K]

/-- Silverman's alternate characterization, in every finite or infinite
number-field completion and for every elliptic Weierstrass equation. -/
theorem completionLocalNeronQuasiFunction_existsUnique (v : Place K)
    (W : WeierstrassCurve v.Completion) [W.IsElliptic] :
    ∃! f, IsLocalNeronQuasiFunction W f := by
  obtain ⟨f, hf, hu⟩ := completionLocalNeronFunction_existsUnique v W
  refine ⟨f, (isLocalNeronQuasiFunction_iff_isLocalNeronFunction W f).mpr hf, ?_⟩
  exact fun g hg ↦ hu g ((isLocalNeronQuasiFunction_iff_isLocalNeronFunction W g).mp hg)

/-- The weighted global decomposition with the same native place summands,
identified instead through the quasi-parallelogram characterization. -/
theorem numberFieldNeronTateHeight_eq_sum_neronQuasiFunctions
    (W : WeierstrassCurve K) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0})
    (f : ∀ v : Place K, {Q : (W.baseChange v.Completion).toAffine.Point // Q ≠ 0} → ℝ)
    (hf : ∀ v : Place K, IsLocalNeronQuasiFunction (W.baseChange v.Completion) (f v)) :
    numberFieldNeronTateHeight W P.1 / (Module.finrank ℚ K : ℝ) =
      ∑ᶠ v : Place K, v.weight * f v
        ⟨baseChangePointHom v.Completion W P.1, fun h ↦
          P.2 (baseChangePointHom_injective _ W
            (h.trans (map_zero (baseChangePointHom v.Completion W)).symm))⟩ := by
  exact numberFieldNeronTateHeight_eq_sum_neronFunctions W P f (fun v ↦
    (isLocalNeronQuasiFunction_iff_isLocalNeronFunction (W.baseChange v.Completion) (f v)).mp (hf v))

end AllCompletions

end TruthMines.Core.NumberTheory.EllipticArithmetic

end

end
