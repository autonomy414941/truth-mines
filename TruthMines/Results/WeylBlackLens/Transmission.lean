module

public import TruthMines.Results.WeylBlackLens.CorrectedFlow
public import TruthMines.Results.WeylBlackLens.Directions
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The jump at a puncture and the identity at an ordinary cut
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Collar

def edge (m : Collar) (d : End) (i k : ℝ) :=
  m.Q k (0,if i = 0 then d.sign else i)

/-- The crossing in either direction. Its dependence on k is computed
from the two traces, not supplied by the reconstruction hypotheses. -/
def jump (m : Collar) (d : End) (i k : ℝ) :=
  if i = 0 then 1 - (d.sign*k⁻¹) • m.difference else 1

variable {m : Collar} {w : Weyl} {i k : ℝ}

theorem edge_germ (h : m.Regular w) (d : End) (i k : ℝ) :
    ∀ᶠ z in d.germ i, m.Q k (0,z) = m.edge d i k := by
  by_cases he : i = 0
  · subst i
    filter_upwards [d.toward 0] with z hz
    cases d
    · have hl : z < 0 := hz
      norm_num [edge,End.sign,Q,h.axis,hl.not_gt]
    · have hl : 0 < z := hz
      norm_num [edge,End.sign,Q,h.axis,hl]
  · simp only [edge,ite_eq_right he]
    exact (constant_axis h k he).filter_mono (d.germ_le i)

theorem edge_open (m : Collar) (d : End) (k : ℝ) (hi : i ≠ 0) :
    m.edge d i k = m.Q k (0,i) := by simp [edge,hi]

theorem nil (h : m.Regular w) : m.difference * m.difference = 0 := by
  obtain ⟨a,n,hn,he⟩ := h.form
  rw [he,vecMulVec_mul_vecMulVec,hn]
  simp

theorem edge_jump (h : m.Regular w) (d : End) (i k : ℝ) :
    m.edge d i k * m.jump d i k = m.edge d.other i k := by
  by_cases hi : i = 0
  · subst i
    cases d
    · norm_num [jump,edge,End.sign,End.other,Q,h.axis]
    · norm_num [jump,edge,End.sign,End.other,Q,h.axis]
      simp only [add_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,nil h]
      module
  · simp [edge,jump,hi]

theorem jump_inverse (h : m.Regular w) (d : End) (i k : ℝ) :
    m.jump d i k * m.jump d.other i k = 1 := by
  by_cases hi : i = 0
  · simp only [jump,ite_eq_left hi,End.sign_other,sub_mul,mul_sub,one_mul,mul_one,
      smul_mul_assoc,mul_smul_comm,nil h]
    module
  · simp [jump,hi]

theorem jump_det (h : m.Regular w) (d : End) (i k : ℝ) :
    (m.jump d i k).det = 1 := by
  by_cases hi : i = 0
  · obtain ⟨a,n,hn,he⟩ := h.form
    have ht := det_dyad ((d.sign*k⁻¹) • a) n
    rw [dotProduct_smul,hn,smul_zero,zero_sub,smul_vecMulVec] at ht
    rw [jump,ite_eq_left hi,he,show ∀ M : Mat, 1-M = -(-1+M) from fun M => by abel,
      det_neg,ht]
    norm_num
  · simp [jump,hi]

theorem jump_limit (m : Collar) (d : End) (he : k ≠ i) : ContinuousAt (m.jump d i) k := by
  by_cases hi : i = 0
  · subst i
    have ht : ContinuousAt (fun t => d.sign*t⁻¹) k := continuousAt_const.mul
      (continuousAt_id.inv₀ he)
    unfold jump
    simp only
    exact (tendsto_const_nhds (x := (1:Mat))).sub (ht.tendsto.smul_const m.difference)
  · rw [show m.jump d i = fun _ => 1 by ext; simp [jump,hi]]
    exact continuousAt_const

end Collar

/-! ## Composition and inversion of the junction factors -/

namespace Line

def turn (c : Line) (d : End) (i k : ℝ) :=
  (c.beside d i).back i k * c.collar.jump d i k * (c.beside d.other i).X i k

def walk (c : Line) (d : End) (T : Finset ℝ) (k : ℝ) :=
  ((d.order T).map (fun i => c.turn d i k)).prod

def incoming (c : Line) (d : End) (S : Finset ℝ) (x k : ℝ) :=
  c.walk d.other (d.side S x) k

variable {c : Line} {w : Weyl} {S T : Finset ℝ} {d : End} {i k : ℝ}

@[simp] theorem walk_empty (c : Line) (d : End) (k : ℝ) : c.walk d ∅ k = 1 := by
  simp [walk]

@[simp] theorem walk_single (c : Line) (d : End) (i k : ℝ) :
    c.walk d {i} k = c.turn d i k := by simp [walk]

theorem walk_add (h : ∀ j ∈ T, d.before i j) (c : Line) (k : ℝ) :
    c.walk d (insert i T) k = c.turn d i k * c.walk d T k ∧
    c.walk d.other (insert i T) k = c.walk d.other T k * c.turn d.other i k := by
  simp [walk,(End.order_add h).1,(End.order_add h).2]

theorem walk_partition (c : Line) (d : End) {x : ℝ} (hx : x ∉ S) (k : ℝ) :
    c.walk d S k = c.walk d (d.side S x) k * c.incoming d.other S x k := by
  have ho := End.order_append (d := d) (S := d.side S x) (T := d.other.side S x)
    fun i hi j hj => End.before_trans (End.mem_side.mp hi).2
      ((d.before_other _ _).mp (End.mem_side.mp hj).2)
  rw [d.side_union hx] at ho
  simp [walk,incoming,ho]

theorem turn_reverse (h : c.Raw w S) (d : End) (hi : i ∈ S) (hk : k ≠ i) :
    c.turn d i k * c.turn d.other i k = 1 := by
  simp only [turn,End.other_other,mul_assoc,← mul_assoc ((c.beside d.other i).X i k)
    ((c.beside d.other i).back i k),Rod.invert' (h.junction _ i hi).1 hk,
    one_mul,← mul_assoc (c.collar.jump d i k) (c.collar.jump d.other i k),
    Collar.jump_inverse h.control, Rod.invert (h.junction _ i hi).1 hk]

theorem turn_det (h : c.Raw w S) (d : End) (hi : i ∈ S) (hk : k ≠ i) :
    (c.turn d i k).det = 1 := by
  rw [turn,det_mul,det_mul,Collar.jump_det h.control,mul_one,Rod.det_back (h.junction _ i hi).1 hk,Rod.det_X (h.junction _ i hi).1,
    inv_mul_cancel₀ (sub_ne_zero.mpr hk)]

theorem walk_reverse (h : c.Raw w S) (d : End) (ht : T ⊆ S) (hk : k ∉ T) :
    c.walk d T k * c.walk d.other T k = 1 := by
  induction T using End.induction d with
  | h₀ => simp
  | step i T ho ih =>
    have hs := (Finset.insert_subset_iff.mp ht)
    have he := not_or.mp (mt Finset.mem_insert.mpr hk)
    rw [(walk_add ho c k).1,(walk_add ho c k).2,mul_assoc,← mul_assoc _ _ (c.turn _ _ _),
      ih hs.2 he.2,one_mul,turn_reverse h _ hs.1 he.1]

theorem walk_det (h : c.Raw w S) (d : End) (ht : T ⊆ S) (hk : k ∉ T) :
    (c.walk d T k).det = 1 := by
  induction T using End.induction d with
  | h₀ => simp
  | step i T ho ih =>
    have hs := Finset.insert_subset_iff.mp ht
    have he := not_or.mp (mt Finset.mem_insert.mpr hk)
    rw [(walk_add ho c k).1,det_mul,turn_det h _ hs.1 he.1,ih hs.2 he.2,one_mul]

theorem walk_limit (c : Line) (d : End) (hk : k ∉ T) : ContinuousAt (c.walk d T) k := by
  induction T using End.induction d with
  | h₀ => rw [show c.walk d ∅ = fun _ => 1 from funext (walk_empty c d)]; exact continuousAt_const
  | step i T ho ih =>
    have he := not_or.mp (mt Finset.mem_insert.mpr hk)
    have ht : ContinuousAt (c.turn d i) k := (((c.beside d i).back_limit he.1).mul
      (c.collar.jump_limit d he.1)).mul (Rod.X_limit (j := c.beside d.other i) tendsto_const_nhds tendsto_id tendsto_const_nhds)
    rw [show c.walk d (insert i T) = (fun k => c.turn d i k * c.walk d T k) from
      funext fun k => (walk_add ho c k).1]
    exact ht.mul (ih he.2)

end Line

end

end TruthMines.Results.WeylBlackLens
