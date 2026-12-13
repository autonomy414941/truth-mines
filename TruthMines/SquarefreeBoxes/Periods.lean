import TruthMines.SquarefreeBoxes.Weighted
import Mathlib.Data.ZMod.Basic

/-! # Complete periods for polynomial congruences in cubes -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type}

lemma output_cast (K : Type) [CommRing K] (F : MvPolynomial α ℤ) (x : α → ℕ) :
    (output F x : K) = eval (fun i => (x i : K)) (MvPolynomial.map (Int.castRingHom K) F) := by
  simpa [output,Function.comp_def] using
    map_eval (Int.castRingHom K) (fun i => (x i : ℤ)) F

lemma same_residue (F : MvPolynomial α ℤ) {q : ℕ} {x y : α → ℕ}
    (h : ∀ i, x i ≡ y i [MOD q]) : (q : ℤ) ∣ output F x ↔ (q : ℤ) ∣ output F y := by
  have he : (fun i => (x i : ZMod q)) = (fun i => (y i : ZMod q)) :=
    funext fun i => (ZMod.natCast_eq_natCast_iff ..).mpr (h i)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    output_cast, output_cast, he]

variable [Fintype α]

def residues (F : MvPolynomial α ℤ) (q N : ℕ) :=
  (cube α N).filter fun x => (q : ℤ) ∣ output F x

def raw (F : MvPolynomial α ℤ) (q N : ℕ) : ℝ := #(residues F q N)

def rho (F : MvPolynomial α ℤ) (q : ℕ) := raw F q q

def frequency (F : MvPolynomial α ℤ) (m : ℕ) : ℝ :=
  rho F (m^2) / ((m : ℝ)^2)^Fintype.card α

lemma frequency_nonneg (F : MvPolynomial α ℤ) (m : ℕ) : 0 ≤ frequency F m := by
  unfold frequency rho raw
  positivity

lemma raw_mono (F : MvPolynomial α ℤ) (q : ℕ) : Monotone (raw F q) := by
  intro m n h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hb,hd⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_cube.mpr (fun i => (mem_cube.mp hb i).trans_le h),hd⟩

lemma raw_mul (F : MvPolynomial α ℤ) {q : ℕ} (hq : 0 < q) (b : ℕ) :
    raw F q (b*q) = (b : ℝ)^Fintype.card α * rho F q := by
  unfold rho raw
  rw [← Nat.cast_pow, ← card_cube, ← Nat.cast_mul, ← card_product]
  apply congrArg Nat.cast
  apply card_bij (fun x _ => ((fun i => x i / q), (fun i => x i % q)))
  · intro x hx
    obtain ⟨hb,hd⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_cube.mpr (fun i => (Nat.div_lt_iff_lt_mul hq).mpr
      (mem_cube.mp hb i)), mem_filter.mpr ⟨mem_cube.mpr (fun i => Nat.mod_lt _ hq),
        (same_residue F (fun i => Nat.mod_modEq (x i) q)).mpr hd⟩⟩
  · intro x _ y _ he
    obtain ⟨hd,hm⟩ := Prod.mk.inj he
    funext i
    exact (Nat.mod_add_div (x i) q).symm.trans ((congrArg₂ (· + ·) (congrFun hm i)
      (congrArg (q * ·) (congrFun hd i))).trans (Nat.mod_add_div (y i) q))
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨hv,hd⟩ := mem_filter.mp hv
    let x (i : α) := v i + u i * q
    have hm (i) : x i % q = v i := by
      rw [show x i = _ from rfl, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_cube.mp hv i)]
    refine ⟨x,mem_filter.mpr ⟨mem_cube.mpr ?_,(same_residue F (y := v)
      (fun i => (hm i).trans (Nat.mod_eq_of_lt (mem_cube.mp hv i)).symm)).mpr hd⟩,
      Prod.ext (funext ?_) (funext hm)⟩
    · intro i
      exact (Nat.add_lt_add_right (mem_cube.mp hv i) (u i*q)).trans_le
        (by rw [add_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right q (mem_cube.mp hu i))
    · intro i
      change (v i + u i * q) / q = u i
      rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (mem_cube.mp hv i), zero_add]

end SquarefreeBoxes
