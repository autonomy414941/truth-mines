module

public import TruthMines.Results.JacobianIntermediate.Cofactor
public import TruthMines.Results.JacobianConsecutive.Crossing

/-!
# Descending to the next face or to weight zero
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

/-- We stop a branch as soon as the first polynomial has weight zero.
The second polynomial plays no role in choosing the next face. -/
structure Step (u v i : ℤ) (k : ℕ) (P : LaurentPolyY K) (r s : ℤ) : Prop where
  pos : 0 < r
  prim : r.gcd s=1
  slope : u*s<v*r
  lim : Bound r s (r*i+s*k) P
  nonneg : 0 ≤ r*i+s*k
  split : 0 < r*i+s*k → Below r s (r*i+s*k) k P

private theorem cut_test (hr : 0<r) (hk : 0<k) (i s : ℤ) :
    ((-(i:ℚ)/(k:ℚ) ≤ (s:ℚ)/r) ↔ 0≤r*i+s*(k:ℤ)) ∧
    ((-(i:ℚ)/(k:ℚ) < (s:ℚ)/r) ↔ 0<r*i+s*(k:ℤ)) := by
  rw [div_le_div_iff₀ (by exact_mod_cast hk) (by exact_mod_cast hr),
    div_lt_div_iff₀ (by exact_mod_cast hk) (by exact_mod_cast hr)]
  rw [← Int.cast_neg,← Int.cast_mul,← Int.cast_natCast (R:=ℚ) k,← Int.cast_mul,
    Int.cast_le,Int.cast_lt]
  constructor <;> constructor <;> intro <;> linarith

theorem next_step (hu : 0<u) (hk : 0<k) (hd : 0<u*i+v*k)
    (h : Bottom u v i k P) : ∃ r s, Step u v i k P r s := by
  let y := -(i:ℚ)/(k:ℚ)
  let l := insert y (slopes P i k)
  have hy : y ∈ l := Finset.mem_insert_self _ _
  have hn : l.Nonempty := ⟨y,hy⟩
  let x := l.max' hn
  let r : ℤ := x.den
  let s := x.num
  have hr : 0<r := by unfold r;exact_mod_cast x.den_pos
  have hg : r.gcd s=1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact x.reduced.symm
  have hx : (s:ℚ)/r=x := by simpa only [r,s,Int.cast_natCast] using x.num_div_den
  have hm : (s:ℚ)/r ∈ l := hx.symm ▸ Finset.max'_mem _ hn
  have hmax (q : ℚ) (hq : q ∈ l) : q ≤ (s:ℚ)/r := by
    rw [hx]
    exact Finset.le_max' _ _ hq
  have ht : u*s<v*r := by
    have hh : (s:ℚ)/r < (v:ℚ)/u := by
      rcases Finset.mem_insert.mp hm with e|e
      · rw [e];exact (cut_test hu hk i v).2.mpr hd
      exact h.before hu e
    rw [div_lt_div_iff₀ (by exact_mod_cast hr) (by exact_mod_cast hu),mul_comm] at hh
    exact_mod_cast hh
  have hb := h.supports hu hr ht (fun q hq => hmax q (Finset.mem_insert_of_mem hq))
  refine ⟨r,s,hr,hg,ht,hb,(cut_test hr hk i s).1.mp (hmax _ hy),?_⟩
  intro he
  have hl := (cut_test hr hk i s).2.mpr he
  exact reaches hr ((Finset.mem_insert.mp hm).resolve_left hl.ne')

theorem Step.degree (w : Step u v i k P r s) (h : Bottom u v i k P) :
    (face r s (r*i+s*k) P).natDegree=k := by
  apply h.tip.degree w.pos.ne' rfl
  intro x y hxy he
  by_contra! hn
  have ht : u*x+v*(y:ℤ) ≤ u*i+v*k := h.bound _ hxy
  have hs := mul_lt_mul_of_pos_right w.slope (show 0<(y:ℤ)-k by omega)
  linarith only [hs,mul_le_mul_of_nonneg_right ht w.pos.le,congrArg (u*·) he]

end
end TruthMines.JacobianIntermediate
