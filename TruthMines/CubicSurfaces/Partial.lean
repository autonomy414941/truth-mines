import TruthMines.CubicSurfaces.Modes

/-! # Logarithmic two-by-two minors on the surface -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m] {F : Form}
  {z : Slot m → L} {c : Fin m → L}

def pd (b : IsTranscendenceBasis ℚ z) (i : Fin m) (k : Fin 2) :=
  deriv (kaehlerBasis b) (some (i,k))

omit [NeZero m] in
lemma pd_entry (h : IsTranscendenceBasis ℚ z) (i : Fin m) (k : Fin 2) (j : Slot m) :
    pd h i k (z j) = if j = some (i,k) then 1 else 0 := deriv_apply h _ _

lemma pd_shear (h : IsTranscendenceBasis ℚ z) (i : Fin m) :
    pd h i 0 (shear z i) = 1 := by
  by_cases hi : i = 0
  · simp [shear,hi,pd_entry]
  simp [shear,hi,linear,map_sub,map_add,Derivation.leibniz,pd_entry,Ne.symm hi]

lemma shear_ne (h : IsTranscendenceBasis ℚ z) (i : Fin m) :
    shear z i ≠ 0 := by
  intro he
  have hh := pd_shear h i
  rw [he,map_zero] at hh
  exact zero_ne_one hh

lemma Model.area_eq (s : Model F z c) (h : F.IsHomogeneous 3)
    (i : Fin m) (a : Mode m) :
    area (pd s.basis i 0) (pd s.basis i 1) (pair z c i a) =
      localJac F z c i a / grad F z c i 2 := by
  have hn := s.basis.1.ne_zero
  cases a with
  | none =>
    simp [pair,area,logDer,pd_shear,pd_entry,localJac]
    have := s.regular i
    field_simp
  | some k =>
    rw [pair,localJac]
    apply ordinary_det _ _ _ _ _ _ _ _ _ (hn _) (hn _) (s.nz i) (s.regular i)
    · change pd _ i 0 (z (some (i,0))) = 1
      simp [pd_entry]
    · change pd _ i 1 (z (some (i,0))) = 0
      simp [pd_entry]
    · change pd _ i 0 (z (some (i,1))) = 0
      simp [pd_entry]
    · change pd _ i 1 (z (some (i,1))) = 1
      simp [pd_entry]
    · change pd _ i 0 (c i) = _
      rw [s.implicit]
      simp [pd_entry]
    · change pd _ i 1 (c i) = _
      rw [s.implicit]
      simp [pd_entry]
    · have he := euler_value h _ (s.equation i)
      rw [Fin.sum_univ_four,show lift z c i 3 = 1 from rfl,one_mul] at he
      exact he

lemma Model.off_block (s : Model F z c) (a : Mode m)
    (i k : Fin m) (h : k < i) (j r : Fin 2) :
    logDer (pd s.basis i j) (pair z c k a r) = 0 := by
  have hk := h.ne
  have hi : 0 ≠ i := (Fin.zero_le k).trans_lt h |>.ne
  cases a with
  | none =>
    by_cases hz : k = 0 <;> fin_cases r <;>
      simp [pair,logDer,shear,hz,linear,Derivation.leibniz,pd_entry,hk,hi]
  | some f =>
    rw [pair]
    apply ordinary_const
    · change pd _ i j (z (some (k,0))) = 0
      simp [pd_entry,hk]
    · change pd _ i j (z (some (k,1))) = 0
      simp [pd_entry,hk]
    · change pd _ i j (c k) = 0
      rw [s.implicit]
      simp [pd_entry,hk]

end CubicSurfaces
