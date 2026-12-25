/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Verschiebung
public import Mathlib.RingTheory.WittVector.Frobenius
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

/-!
# The native truncated Witt-vector filtration

The coefficientwise ring maps and Verschiebung of full Witt vectors
descend to the actual truncated Witt-vector rings. The first coefficient
and Verschiebung give the natural additive short exact sequence.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable {p : ℕ} [Fact p.Prime]
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

local notation "W" => TruncatedWittVector p

theorem truncatedWittMap_comp (n : ℕ) (f : R →+* S) (g : S →+* T) :
    WittPacking.map (q := p) (e := n) (g.comp f) =
      (WittPacking.map (q := p) (e := n) g).comp (WittPacking.map (q := p) (e := n) f) := by
  ext x i
  simp only [WittPacking.coeff_map,RingHom.comp_apply]

theorem truncatedWittMap_id (n : ℕ) :
    WittPacking.map (q := p) (e := n) (RingHom.id R) = RingHom.id (W n R) := by
  ext x i
  simp only [WittPacking.coeff_map,RingHom.id_apply]

theorem truncatedWittMap_injective (n : ℕ) (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (WittPacking.map (q := p) (e := n) f) := by
  intro x y h
  ext i
  apply hf
  simpa only [WittPacking.coeff_map] using congrArg (fun z : W n S => z.coeff i) h

theorem truncatedWittMap_truncate (n : ℕ) (f : R →+* S) (x : WittVector p R) :
    WittPacking.map (q := p) (e := n) f (WittVector.truncate n x) =
      WittVector.truncate n (WittVector.map f x) := by
  ext i
  simp only [WittPacking.coeff_map,WittVector.coeff_truncate,WittVector.map_coeff]

theorem truncate_truncatedWittMap {m n : ℕ} (h : m ≤ n) (f : R →+* S) (x : W n R) :
    TruncatedWittVector.truncate h (WittPacking.map (q := p) (e := n) f x) =
      WittPacking.map (q := p) (e := m) f (TruncatedWittVector.truncate h x) := by
  ext i
  rw [TruncatedWittVector.coeff_truncate,WittPacking.coeff_map,
    WittPacking.coeff_map,TruncatedWittVector.coeff_truncate]

private def truncatedVFun (n : ℕ) (x : W n R) : W (n+1) R :=
  TruncatedWittVector.mk p (Fin.cases 0 (fun i => x.coeff i))

private theorem truncatedVFun_truncate (n : ℕ) (x : WittVector p R) :
    truncatedVFun n (WittVector.truncate n x) =
      WittVector.truncate (n+1) (WittVector.verschiebung x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [truncatedVFun]
  · simp [truncatedVFun]

/-- Verschiebung from length n to length n+1, with the genuine Witt
addition. -/
def truncatedVerschiebung (n : ℕ) : W n R →+ W (n+1) R where
  toFun := fun x => TruncatedWittVector.mk p (Fin.cases 0 (fun i => x.coeff i))
  map_zero' := by
    change truncatedVFun n (0 : W n R) = 0
    rw [← map_zero (WittVector.truncate (p := p) (R := R) n),
      truncatedVFun_truncate,map_zero,map_zero]
  map_add' := by
    intro x y
    change truncatedVFun n (x+y) = truncatedVFun n x + truncatedVFun n y
    obtain ⟨x,rfl⟩ := WittVector.truncate_surjective (p := p) n R x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective (p := p) n R y
    rw [← map_add,truncatedVFun_truncate,map_add,map_add,
      truncatedVFun_truncate,truncatedVFun_truncate]

@[simp]
theorem truncatedVerschiebung_coeff_zero (n : ℕ) (x : W n R) :
    (truncatedVerschiebung n x).coeff 0 = 0 := rfl

@[simp]
theorem truncatedVerschiebung_coeff_succ (n : ℕ) (x : W n R) (i : Fin n) :
    (truncatedVerschiebung n x).coeff i.succ = x.coeff i := rfl

theorem truncatedVerschiebung_injective (n : ℕ) :
    Function.Injective (truncatedVerschiebung (p := p) (R := R) n) := by
  intro x y h
  ext i
  exact congrArg (fun z : W (n+1) R => z.coeff i.succ) h

/-- The first coefficient of a nonempty truncated Witt vector as a
ring homomorphism. -/
def truncatedFirstCoeff (n : ℕ) : W (n+1) R →+* R where
  toFun x := x.coeff 0
  map_zero' := TruncatedWittVector.coeff_zero p (n+1) R 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := R) (n+1)),
      WittVector.coeff_truncate]
    exact WittVector.one_coeff_zero p R
  map_add' := by
    intro x y
    obtain ⟨x,rfl⟩ := WittVector.truncate_surjective (p := p) (n+1) R x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective (p := p) (n+1) R y
    rw [← map_add,WittVector.coeff_truncate,WittVector.coeff_truncate,
      WittVector.coeff_truncate]
    exact WittVector.add_coeff_zero _ _
  map_mul' := by
    intro x y
    obtain ⟨x,rfl⟩ := WittVector.truncate_surjective (p := p) (n+1) R x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective (p := p) (n+1) R y
    rw [← map_mul,WittVector.coeff_truncate,WittVector.coeff_truncate,
      WittVector.coeff_truncate]
    exact WittVector.mul_coeff_zero _ _

theorem truncatedFirstCoeff_surjective (n : ℕ) :
    Function.Surjective (truncatedFirstCoeff (p := p) (R := R) n) := by
  intro x
  exact ⟨TruncatedWittVector.mk p (fun _ => x),rfl⟩

theorem truncatedVerschiebung_exact (n : ℕ) (x : W (n+1) R) :
    truncatedFirstCoeff n x = 0 ↔ x ∈ Set.range (truncatedVerschiebung n) := by
  constructor
  · intro hx
    refine ⟨TruncatedWittVector.mk p (fun i => x.coeff i.succ),?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx.symm
    · rfl
  · rintro ⟨y,rfl⟩
    rfl

theorem truncatedWittMap_verschiebung (n : ℕ) (f : R →+* S) (x : W n R) :
    WittPacking.map (q := p) (e := (n+1)) f (truncatedVerschiebung n x) =
      truncatedVerschiebung n (WittPacking.map (q := p) (e := n) f x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

theorem truncatedWittMap_firstCoeff (n : ℕ) (f : R →+* S) (x : W (n+1) R) :
    truncatedFirstCoeff n (WittPacking.map (q := p) (e := (n+1)) f x) = f (truncatedFirstCoeff n x) := by
  change (WittPacking.map (q := p) (e := n+1) f x).coeff 0 = f (x.coeff 0)
  exact WittPacking.coeff_map f x 0

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
