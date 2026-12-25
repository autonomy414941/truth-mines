module

import Mathlib.Tactic.FinCases
public import TruthMines.Results.TridiscGrowth.Energy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The commuting triple

The range of the two arrays defining the energy is a subspace of a finite
Euclidean space. Contractivity allows the lattice translations to descend to it.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.TridiscGrowth

variable {m : ℕ}

abbrev Ambient (m : ℕ) := EuclideanSpace ℂ (↥(box m) ⊕ ↥(box m))

def embed (m : ℕ) : Coeff →ₗ[ℂ] Ambient m where
  toFun f := WithLp.toLp 2 <| Sum.elim
    (fun v => (Real.sqrt (weight m v.val) : ℂ) * f v.val)
    (fun r => hankel m f r.val / (Real.sqrt (weight m r.val) : ℂ))
  map_add' f g := by
    ext x
    cases x <;> simp [mul_add, add_div]
  map_smul' c f := by
    ext x
    cases x <;> simp [mul_left_comm, mul_div_assoc]

abbrev Model (m : ℕ) := ↥(LinearMap.range (embed m))
def pack (m : ℕ) : Coeff →ₗ[ℂ] Model m := (embed m).rangeRestrict

lemma pack_surj (m : ℕ) : Function.Surjective (pack m) :=
  (embed m).surjective_rangeRestrict

lemma pack_norm (m : ℕ) (f : Coeff) : ‖pack m f‖ ^ 2 = energy m f := by
  change ‖embed m f‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  unfold energy
  rw [← sum_finset_coe (input m f), ← sum_finset_coe (output m f)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun v _ => ?_
    change ‖(Real.sqrt (weight m v.val) : ℂ) * f v.val‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (weight_pos m v.val).le]
    rfl
  · refine sum_congr rfl fun r _ => ?_
    change ‖hankel m f r.val / (Real.sqrt (weight m r.val) : ℂ)‖ ^ 2 = _
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (weight_pos m r.val).le]
    rfl

lemma pack_vanish {f : Coeff} (hf : ∀ v ∈ box m, f v = 0) : pack m f = 0 := by
  apply Subtype.ext
  change embed m f = 0
  ext x
  cases x with
  | inl v =>
    change (Real.sqrt (weight m v.val) : ℂ) * f v.val = 0
    rw [hf v.val v.property, mul_zero]
  | inr r =>
    change hankel m f r.val / (Real.sqrt (weight m r.val) : ℂ) = 0
    rw [hankel_apply]
    have hz (j : Leaf m) : readSite f r.val j = 0 := by
      unfold readSite
      split
      · exact hf _ (below_tip (j := j) (fun _ => Nat.sub_le _ _))
      · rfl
    simp [hz]

lemma pack_move_le (m : ℕ) (a : Axis) (f : Coeff) :
    ‖pack m (move (step a) f)‖ ≤ ‖pack m f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [pack_norm, pack_norm]
  exact energy_move m a f

lemma pack_ker (m : ℕ) (a : Axis) :
    LinearMap.ker (pack m) ≤ LinearMap.ker ((pack m).comp (move (step a))) := by
  intro f hf
  have he := pack_move_le m a f
  rw [LinearMap.mem_ker.mp hf, norm_zero] at he
  exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp he)

def triple (m : ℕ) (a : Axis) : Model m →L[ℂ] Model m :=
  LinearMap.toContinuousLinearMap
    (LinearMap.liftOfSurjective (pack_surj m) ⟨_, pack_ker m a⟩)

lemma triple_pack (m : ℕ) (a : Axis) (f : Coeff) :
    triple m a (pack m f) = pack m (move (step a) f) :=
  LinearMap.equivOfSurjective_apply (pack_surj m) (pack_ker m a)

lemma triple_contract (m : ℕ) (a : Axis) : ‖triple m a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  obtain ⟨f, rfl⟩ := pack_surj m x
  rw [triple_pack, one_mul]
  exact pack_move_le _ _ _

lemma triple_commute (m : ℕ) (a b : Axis) : Commute (triple m a) (triple m b) := by
  change triple m a * triple m b = triple m b * triple m a
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := pack_surj m x
  simp only [mul_apply_eq_comp, triple_pack, move_move]
  rw [add_comm]

lemma triple_pow (m : ℕ) (a : Axis) (n : ℕ) (f : Coeff) :
    (triple m a ^ n) (pack m f) = pack m (move (n • step a) f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, triple_pack, move_move,
      succ_nsmul, add_comm]

lemma triple_nilpotent (m : ℕ) (a : Axis) : IsNilpotent (triple m a) := by
  refine ⟨size m + 1, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := pack_surj m x
  rw [triple_pow]
  apply pack_vanish
  intro v hv
  have hn : ¬(size m + 1) • step a ≤ v := by
    intro h
    have := (h a).trans (in_box.mp hv a)
    simp [Pi.smul_apply] at this
  rw [move_apply, ite_eq_right hn]

lemma triple_monomial (m : ℕ) (v : Point) (f : Coeff) :
    (triple m 0 ^ v 0 * triple m 1 ^ v 1 * triple m 2 ^ v 2) (pack m f) =
      pack m (move v f) := by
  simp only [mul_apply_eq_comp, triple_pow, move_move]
  have he : v 0 • step 0 + (v 1 • step 1 + v 2 • step 2) = v := by
    funext a
    fin_cases a <;> simp [step]
  rw [he]

end TruthMines.Results.TridiscGrowth
