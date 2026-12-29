module

public import TruthMines.Results.ExponentialSubspace.Frequencies
public import TruthMines.Results.ExponentialSubspace.Weighted

/-! # The finite-dimensional differential system of a frequency set -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module Finset
open scoped Nat
open TruthMines.Core.NumberTheory.Transcendence.Hermite

variable {s : Finset ℂ}

def coefficient (s : Finset ℂ) (k : ℕ) : Dual ℚ (space s) where
  toFun u := (Algebra.linearMap ℚ ℂ).leftInverse (moment u.val k)
  map_add' u v := map_add _ (moment u.val k) (moment v.val k)
  map_smul' q u := map_smul _ q (moment u.val k)

lemma coefficient_cast (k : ℕ) (u : space s) :
    (coefficient s k u : ℂ) = u.val (fun z => z^k) := by
  obtain ⟨q, hq⟩ := rational_iff.mp (u.property.2 k)
  change (((Algebra.linearMap ℚ ℂ).leftInverse (moment u.val k) : ℚ) : ℂ) = moment u.val k
  rw [← hq]
  have hi : LinearMap.ker (Algebra.linearMap ℚ ℂ) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective
  change (((Algebra.linearMap ℚ ℂ).leftInverse ((Algebra.linearMap ℚ ℂ) q) : ℚ) : ℂ) = q
  rw [LinearMap.leftInverse_apply_of_inj hi]

def moments (s : Finset ℂ) : space s →ₗ[ℚ] (Fin s.card → ℚ) :=
  LinearMap.pi fun i => coefficient s i.val

lemma moments_injective (s : Finset ℂ) : Function.Injective (moments s) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hm (i : Fin s.card) : u.val (fun z => z^i.val) = 0 := by
    rw [← coefficient_cast, show coefficient s i.val u = 0 from congrFun hu i, Rat.cast_zero]
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  obtain ⟨a, ha⟩ := (jets_bijective (x := fun z : s => z.val) (m := fun _ => 1)
    (N := s.card) Subtype.val_injective (by simp)).surjective (fun z _ => f z.val)
  have he : u.val f = u.val (∑ i, a i • fun z : ℂ => z^i.val) := by
    apply u.property.1
    intro z hz
    have h := congrFun (congrFun ha ⟨z,hz⟩) 0
    simpa [jets, Finset.sum_apply] using h.symm
  rw [he, map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul, hm i, smul_zero]

instance space_finite (s : Finset ℂ) : FiniteDimensional ℚ (space s) :=
  Module.Finite.of_injective (moments s) (moments_injective s)

lemma space_rank_le (s : Finset ℂ) : finrank ℚ (space s) ≤ s.card := by
  simpa using LinearMap.finrank_le_finrank_of_injective (moments_injective s)

lemma space_rank_pos (h : (0 : ℂ) ∈ s) : 0 < finrank ℚ (space s) := by
  rw [finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
  intro he
  have hz : atZero ∈ space s := atZero_mem h
  rw [he, Submodule.mem_bot] at hz
  have he' := atZero_exp
  simp [hz] at he'

/-- Negative differentiation. Its exponential translates X = 1 back to X = 0. -/
def backward (s : Finset ℂ) : End ℚ (space s) where
  toFun u := ⟨{ toFun h := u.val (fun z => -z * h z)
                map_add' h k := by
                  simp only [Pi.add_apply, mul_add]
                  exact map_add u.val (fun z => -z * h z) (fun z => -z * k z)
                map_smul' a h := by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ a]
                  exact map_smul u.val a (fun z => -z * h z) }, by
    constructor
    · intro a b hab
      apply u.property.1
      exact fun z hz => congrArg _ (hab z hz)
    · intro n
      change u.val (fun z => -z * z^n) ∈ rationals
      have he : (fun z : ℂ => -z * z^n) = -(fun z => z^(n+1)) := by
        ext z
        simp [pow_succ', neg_mul]
      rw [he, map_neg]
      exact rationals.neg_mem (u.property.2 _)⟩
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

lemma backward_pow (u : space s) (n : ℕ) (h : ℂ → ℂ) :
    ((backward s ^ n) u).val h = u.val (fun z => (-z)^n * h z) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.mul_apply]
    change ((backward s ^ n) u).val (fun z => -z * h z) = _
    rw [ih]
    simp only [pow_succ, mul_assoc]

variable {ι : Type}

def system (ι : Type) (s : Finset ℂ) : End ℚ (ι → space s) :=
  LinearMap.pi fun i => (backward s).comp (LinearMap.proj i)

lemma system_pow (v : ι → space s) (n : ℕ) (i : ι) :
    (system ι s ^ n) v i = (backward s ^ n) (v i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' (backward s), End.mul_apply, End.mul_apply, ← ih]
    rfl

def observe (s : Finset ℂ) (i : ι) : Dual ℚ (ι → space s) :=
  (coefficient s 0).comp (LinearMap.proj i)

lemma system_detects (ι : Type) (s : Finset ℂ) :
    Detects (system ι s) (observe s) := by
  intro v hv
  by_contra! h
  apply hv
  funext i
  apply moments_injective s
  rw [Pi.zero_apply, map_zero]
  funext n
  apply Rat.cast_injective (α := ℂ)
  change (coefficient s n.val (v i) : ℂ) = ((0 : ℚ) : ℂ)
  rw [coefficient_cast, Rat.cast_zero]
  have hz := congrArg (fun q : ℚ => (q : ℂ)) (h n.val i)
  change (coefficient s 0 ((system ι s ^ n.val) v i) : ℂ) = ((0 : ℚ) : ℂ) at hz
  rw [coefficient_cast, system_pow, backward_pow, Rat.cast_zero] at hz
  have he : (fun z : ℂ => (-z)^n.val * z^0) = (-1 : ℂ)^n.val • (fun z => z^n.val) := by
    ext z
    simp [← mul_pow]
  rw [he, map_smul, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by simp)

end TruthMines.ExponentialSubspace
