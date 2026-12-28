module

public import TruthMines.Results.WeylBlackLens.BoundaryFlow
public import TruthMines.Results.WeylBlackLens.TransportData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Reconstruction of every regular axis and horizon datum
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

@[simp] theorem trJ : Jᵀ = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem detJ : J.det = 1 := by norm_num [J,det_fin_three]

@[simp] theorem squareJ : J * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J,mul_apply,Fin.sum_univ_succ,one_apply]

theorem Rod.value_symm {w : Weyl} {S : Finset ℝ} (h : w.Vacuum S) (j : Rod) (k : ℝ) :
    (j.value w k)ᵀ = j.value w k := by
  rw [value,transpose_add,transpose_neg,h.symmetry _ le_rfl,transpose_smul,transpose_vecMulVec]

namespace Line

variable {c : Line} {w : Weyl} {S : Finset ℝ} {k : ℝ}

theorem local_trace (h : c.Regular w S) (hk : k ∉ S) (d : End) :
    ∀ᶠ r in 𝓝[>] 0, (c.atRod k).frame (k+d.sign*r) ∧
      c.endAt d S k r = (c.atRod k).X (k+d.sign*r) k * c.incoming d S k k := by
  have ht : Tendsto (fun r => k+d.sign*r) (𝓝[>] 0) (𝓝 k) := by
    simpa using! ((tendsto_id.const_mul d.sign).const_add k).mono_left
      (show 𝓝[>] 0 ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  exact ht.eventually (propagate_local h.toRaw d k hk)

/-- Collapse the normalized arc on an arbitrary open interval.
This is a direct consequence of the differential equations. -/
theorem trace_identity (h : c.Regular w S) (hk : k ∉ S) :
    c.incoming .left S k k * J * (c.incoming .right S k k)ᵀ =
      -(c.atRod k).value w k := by
  obtain ⟨u,hu,hi,hz⟩ := normalized_trace h hk
  have hs := h.vac.symmetry (0,k) le_rfl
  have ha := (local_trace h hk .left).and (local_trace h hk .right)
  apply Rod.recovery (h.rod k hk) hs (ha.mono fun _ g => ⟨g.1.1,g.2.1⟩)
  apply (Rod.terminal (h.rod k hk) hs hu hi).congr'
  filter_upwards [ha,hz] with r hr hp
  rw [hp,paired,hr.1.2,hr.2.2]
  simp only [End.sign,transpose_mul,mul_assoc]

theorem from_either_end (h : c.Regular w S) (hk : k ∉ S) (d : End) :
    c.incoming d S k k * J * (c.incoming d.other S k k)ᵀ =
      -(c.atRod k).value w k := by
  cases d
  · exact trace_identity h hk
  · simpa only [End.other,transpose_mul,transpose_neg,transpose_transpose,trJ,mul_assoc,
      Rod.value_symm h.vac] using congrArg Matrix.transpose (trace_identity h hk)

/-- The two end matrices are in the same global Killing basis and
spectral variable here. They use opposite orders of the same junctions. -/
def matrix (c : Line) (d : End) (S : Finset ℝ) (k : ℝ) := -(c.walk d S k * J)

def crossed (c : Line) (d : End) (S : Finset ℝ) (k : ℝ) :=
  c.walk d (d.side S k) k

/-- The spectral data transported to a regular interval agree with
the metric and potentials there, including their absolute scale. -/
theorem reconstruction (h : c.Regular w S) (hk : k ∉ S) (d : End) :
    c.matrix d S k = c.crossed d S k * (c.atRod k).value w k * (c.crossed d S k)ᵀ := by
  have hr : c.crossed d S k * c.incoming d S k k = 1 :=
    walk_reverse h.toRaw d (d.side_subset S k) (fun he => hk (End.mem_side.mp he).1)
  have he := congrArg Matrix.transpose (from_either_end h hk d)
  rw [transpose_neg,Rod.value_symm h.vac,transpose_mul,transpose_transpose,
    transpose_mul,trJ] at he
  rw [matrix,walk_partition c d hk,← neg_inj,neg_neg,← neg_mul,← mul_neg,← he,
    mul_assoc _ _ (c.crossed d S k)ᵀ,mul_assoc _ _ (c.crossed d S k)ᵀ,
    mul_assoc _ _ (c.crossed d S k)ᵀ,← transpose_mul,hr,transpose_one,mul_one,mul_assoc]
  rfl

theorem matrix_symm (h : c.Regular w S) (hk : k ∉ S) (d : End) :
    (c.matrix d S k)ᵀ = c.matrix d S k := by
  rw [reconstruction h hk d,transpose_mul,transpose_mul,transpose_transpose,
    Rod.value_symm h.vac,mul_assoc]

theorem matrix_det (h : c.Regular w S) (hk : k ∉ S) (d : End) :
    (c.matrix d S k).det = -1 := by
  norm_num [matrix,det_neg,det_mul,walk_det h.toRaw d (Finset.Subset.refl S) hk]

theorem opposite (h : c.Regular w S) (hk : k ∉ S) (d : End) :
    c.matrix d S k * (J * c.matrix d.other S k * J) = 1 := by
  simp only [matrix,mul_neg,neg_mul,neg_neg,mul_assoc,squareJ,mul_one]
  rw [← mul_assoc J J,squareJ,one_mul,walk_reverse h.toRaw d (Finset.Subset.refl S) hk]

end Line

end

/-! ## The two outward coordinates on the same boundary -/

namespace End

theorem height_change (d : End) (h x y : ℝ) :
    d.height h x - d.height h y = d.sign * (x-y) := by
  cases d <;> simp [height,sign]

@[simp] theorem height_twice (d : End) (h x : ℝ) : d.height h (d.height h x) = x := by
  cases d <;> simp [height]

@[simp] theorem height_flip (d : End) (h x : ℝ) :
    d.other.height h (h-x) = d.height h x := by cases d <;> simp [other,height]

theorem height_zero (d : End) (h : ℝ) :
    d.height h 0 = d.other.height h h := by cases d <;> simp [other,height]

theorem before_height (d : End) (h x y : ℝ) :
    d.before (d.height h x) (d.height h y) ↔ y < x := by
  cases d <;> simp [height,before]

theorem height_cont (d : End) (h : ℝ) : Continuous (d.height h) := by
  cases d
  · exact continuous_const.sub continuous_id
  · exact continuous_id

theorem to_infinity (d : End) (h : ℝ) : Tendsto (d.height h) atTop d.far := by
  cases d
  · simpa only [height,far,sub_eq_add_neg] using!
      tendsto_atBot_add_const_left atTop h (tendsto_neg_atTop_atBot (G := ℝ))
  · exact tendsto_id

theorem to_out (d : End) (h i : ℝ) :
    Tendsto (d.height h) (𝓝[>] i) (d.germ (d.height h i)) := by
  have ht := ((d.height_cont h).tendsto i).mono_left
    (show 𝓝[>] i ≤ 𝓝 i from nhdsWithin_le_nhds)
  have he : ∀ᶠ z in 𝓝[>] i, d.before (d.height h z) (d.height h i) := by
    simp only [before_height]; exact self_mem_nhdsWithin
  cases d <;> exact tendsto_nhdsWithin_iff.mpr ⟨ht,he⟩

theorem to_in (d : End) (h i : ℝ) :
    Tendsto (d.height h) (𝓝[<] i) (d.other.germ (d.height h i)) := by
  have ht := ((d.height_cont h).tendsto i).mono_left
    (show 𝓝[<] i ≤ 𝓝 i from nhdsWithin_le_nhds)
  have he : ∀ᶠ z in 𝓝[<] i, d.before (d.height h i) (d.height h z) := by
    simp only [before_height]; exact self_mem_nhdsWithin
  cases d <;> exact tendsto_nhdsWithin_iff.mpr ⟨ht,he⟩

theorem mem_cuts (d : End) (e : Rods) (x : ℝ) :
    x ∈ d.cuts e ↔ x ∈ d.sites e ∨ e.h-x ∈ d.other.sites e := by
  simp only [cuts,sites,Side.poles,Finset.mem_union,Finset.mem_image]
  refine or_congr_right ⟨?_,fun he => ⟨_,he,sub_sub_cancel _ _⟩⟩
  rintro ⟨i,hi,rfl⟩
  rwa [sub_sub_cancel]

theorem locate (d : End) (e : Rods) (x : ℝ) :
    d.height e.h x ∈ WeylBlackLens.cuts e ↔ x ∈ d.cuts e := by
  rw [WeylBlackLens.cuts,mem_cuts,mem_cuts]
  cases d <;> simp [height,other,or_comm]

theorem locate' (d : End) (e : Rods) (x : ℝ) :
    d.height e.h x ∈ d.cuts e ↔ x ∈ WeylBlackLens.cuts e := by
  rw [← locate,height_twice]

theorem at_site (d : End) {e : Rods} {x : ℝ} (hx : x ∈ d.sites e) :
    d.height e.h x ∈ WeylBlackLens.cuts e :=
  (d.locate e x).mpr ((d.mem_cuts e x).mpr (Or.inl hx))

theorem separation (d : End) (h x y : ℝ) :
    d.sign * (d.height h x - d.height h y) = x-y := by
  cases d <;> simp [sign,height]

end End

end

end TruthMines.Results.WeylBlackLens
