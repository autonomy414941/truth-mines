module

public import TruthMines.FractionLattices.Lattice
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.FractionLattices

open Matrix

variable {d p t b a : ℕ}

def encode (B : Matrix (Fin d) (Fin d) ℤ) (p : ℕ) :
    (Fin d → ℤ) →+ (Fin d → ZMod p) where
  toFun x i := ((B.adjugate *ᵥ x) i : ZMod p)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mulVec_add]

private theorem multiple {B : Matrix (Fin d) (Fin d) ℤ} (h : B.det = p) (x : Fin d → ℤ) :
    B.adjugate *ᵥ B *ᵥ x = (p : ℤ) • x := by
  rw [mulVec_mulVec, adjugate_mul, h, smul_mulVec, one_mulVec]

private theorem kernel {B : Matrix (Fin d) (Fin d) ℤ} (h : B.det = p) (hp : 0 < p) :
    (encode B p).ker = (toLin' B).range.toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker]
  change encode B p x = 0 ↔ ∃ y, B *ᵥ y = x
  constructor
  · intro hx
    have hh (i : Fin d) : (p : ℤ) ∣ (B.adjugate *ᵥ x) i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hx i)
    choose y hy using hh
    refine ⟨y, ?_⟩
    have hd : B.adjugate.det ≠ 0 := by
      rw [det_adjugate, h]
      exact pow_ne_zero _ (by exact_mod_cast hp.ne')
    apply mulVec_injective_of_det_ne_zero hd
    rw [multiple h]
    exact funext fun i => (hy i).symm
  · rintro ⟨y, rfl⟩
    funext i
    change (((B.adjugate *ᵥ B *ᵥ y) i : ℤ) : ZMod p) = 0
    rw [multiple h]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)

/-- The subgroup order comes from the index of the relation lattice. -/
theorem order_range {B : Matrix (Fin d) (Fin d) ℤ} (h : B.det = p) (hp : 0 < p) :
    Nat.card (encode B p).range = p := by
  rw [← AddSubgroup.index_ker, kernel h hp]
  have hd : B.det ≠ 0 := by rw [h]; exact_mod_cast hp.ne'
  let e := LinearEquiv.ofInjective (toLin' B) (mulVec_injective_of_det_ne_zero hd)
  have he := (toLin' B).range.natAbs_det_equiv e
  change (LinearMap.det (toLin' B)).natAbs = _ at he
  rw [LinearMap.det_toLin', h, Int.natAbs_natCast] at he
  exact he.symm

private theorem lift_word {B : Matrix (Fin d) (Fin d) ℤ} (h : B.det = p)
    {w : Fin d → ZMod p} (hw : w ∈ (encode B p).range)
    (v : Fin d → ℤ) (hv : ∀ i, (v i : ZMod p) = w i) :
    ∃ z, B.adjugate *ᵥ z = v := by
  obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp hw
  have hh (i : Fin d) : (p : ℤ) ∣ v i - (B.adjugate *ᵥ x) i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hv i).symm
  choose y hy using hh
  refine ⟨x + B *ᵥ y, ?_⟩
  rw [mulVec_add, multiple h]
  funext i
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp (hy i)).symm

/-- All representatives of every nonzero word attain the cyclic distance
threshold in at least one coordinate. -/
def Separated (n b : ℕ) (H : AddSubgroup (Fin d → ZMod p)) : Prop :=
  ∀ w ∈ H, w ≠ 0 → ∀ v : Fin d → ℤ, (∀ i, (v i : ZMod p) = w i) →
    ∃ i, (b : ℤ) * p ≤ (n : ℤ) * |v i|

theorem subgroup (ht : 0 < t) (hb : 0 < b) (a d : ℕ) :
    ∃ H : AddSubgroup (Fin d → ZMod (count t b a d)),
      Nat.card H = count t b a d ∧ Separated (width t b a) b H := by
  refine ⟨(encode (basis t b a d) (count t b a d)).range,
    order_range (det_basis ht hb a d) (count_pos ht hb d), ?_⟩
  intro w hw hn v hv
  obtain ⟨z, rfl⟩ := lift_word (det_basis ht hb a d) hw v hv
  apply minimum ht hb
  intro he
  subst z
  exact hn <| funext fun i => by simpa using (hv i).symm

end TruthMines.FractionLattices
