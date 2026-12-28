module

public import TruthMines.Results.WeylBlackLens.Transmission
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Transport of the endpoint pairing across both finite chains
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Line

/-- At a junction take the value from the side nearer the starting end.
Matching will be proved in the corrected chart. -/
def propagate (c : Line) (d : End) (S : Finset ℝ) (k x : ℝ) :=
  (if x ∈ S then c.beside d x else c.atRod x).X x k * c.incoming d S x k

variable {c : Line} {w : Weyl} {S : Finset ℝ} {k x r : ℝ}

theorem propagate_open (c : Line) (d : End) (k : ℝ) (hx : x ∉ S) :
    c.propagate d S k x = (c.atRod x).X x k * c.incoming d S x k := by
  simp [propagate,hx]

theorem propagate_local (h : c.Raw w S) (d : End) (k : ℝ) (hx : x ∉ S) :
    ∀ᶠ z in 𝓝 x, (c.atRod x).frame z ∧
      c.propagate d S k z = (c.atRod x).X z k * c.incoming d S x k := by
  filter_upwards [h.constant x hx,d.interior hx] with z hz g
  refine ⟨by rw [← hz]; exact (h.rod z g.1).dual,?_⟩
  rw [propagate_open _ _ _ g.1,hz,incoming,g.2,incoming]

theorem propagate_det (h : c.Raw w S) (d : End) (hk : k ∉ S) (x : ℝ) :
    (c.propagate d S k x).det = k-x := by
  have hf : (if x ∈ S then c.beside d x else c.atRod x).frame x := by
    split
    · exact (h.junction _ _ ‹_›).1
    · exact (h.rod x ‹_›).dual
  rw [propagate,incoming,det_mul,Rod.det_X hf,walk_det h _ (d.side_subset S x)
    (fun he => hk (End.mem_side.mp he).1),mul_one]

def boundary (c : Line) (d : End) (S : Finset ℝ) (k x : ℝ) :=
  c.collar.edge d x k * c.propagate d S k x

theorem boundary_open (h : c.Raw w S) (d : End) (k : ℝ) (hx : x ∉ S) :
    c.boundary d S k x = c.collar.Q k (0,x) * c.propagate d S k x := by
  have he : x ≠ 0 := fun e => hx (e ▸ h.origin)
  rw [boundary,c.collar.edge_open d k he]

theorem junction_glue (h : c.Raw w S) (d : End) (hx : x ∈ S) (hk : k ∉ S) :
    c.collar.edge d.other x k *
      ((c.beside d.other x).X x k * c.walk d.other (insert x (d.side S x)) k) =
      c.boundary d S k x := by
  have ho : ∀ j ∈ d.side S x, d.other.before x j :=
    fun j hj => (d.before_other _ _).mpr (End.mem_side.mp hj).2
  have he : k ≠ x := by rintro rfl; contradiction
  rw [boundary,propagate,ite_eq_left hx,(walk_add ho c k).1,turn,End.other_other]
  simp only [mul_assoc,← mul_assoc ((c.beside d.other x).X x k) ((c.beside d.other x).back x k),
    Rod.invert' (h.junction _ _ hx).1 he,one_mul,incoming,
    ← mul_assoc (c.collar.edge d.other x k) (c.collar.jump d.other x k),
    Collar.edge_jump h.control,End.other_other]

theorem boundary_cont (h : c.Raw w S) (d : End) (hk : k ∉ S) (x : ℝ) :
    ContinuousAt (c.boundary d S k) x := by
  by_cases hx : x ∈ S
  · have ht (a : End) :
        Tendsto (fun z => (c.beside a x).X z k) (a.germ x) (𝓝 ((c.beside a x).X x k)) :=
      (Rod.X_limit tendsto_id tendsto_const_nhds (h.junction a x hx).2.tendsto).mono_left
        (a.germ_le x)
    apply End.continuous_both d
    · rw [boundary,propagate,ite_eq_left hx]
      apply (((ht d).mul_const (c.incoming d S x k)).const_mul _).congr'
      filter_upwards [h.side d x hx,d.nearby hx,Collar.edge_germ h.control d x k]
        with z hz g he
      rw [boundary_open h _ _ g.1,he,propagate_open _ _ _ g.1,hz,incoming,incoming,g.2.1]
    · rw [← junction_glue h d hx hk]
      apply (((ht d.other).mul_const _).const_mul _).congr'
      filter_upwards [h.side d.other x hx,d.other.nearby hx,
        Collar.edge_germ h.control d.other x k] with z hz g he
      rw [End.other_other] at g
      rw [boundary_open h _ _ g.1,he,propagate_open _ _ _ g.1,hz,incoming,g.2.2]
  · unfold ContinuousAt
    have he : x ≠ 0 := fun e => hx (e ▸ h.origin)
    rw [boundary_open h d k hx,propagate_open c d k hx]
    apply (((Rod.X_limit tendsto_id tendsto_const_nhds
      (h.rod x hx).potential.continuousAt.tendsto).mul_const _).const_mul _).congr'
    filter_upwards [propagate_local h d k hx,d.interior hx,
      Collar.constant_axis h.control k he] with z hz g eq
    rw [boundary_open h _ _ g.1,eq,hz.2,id_eq]

theorem propagate_far (h : c.Raw w S) (d : End) (k : ℝ) :
    ∀ᶠ z in d.far, c.propagate d S k z = (c.outer d).X z k := by
  filter_upwards [d.beyond S,h.endRod d] with z hz he
  rw [propagate_open _ _ _ hz.1,he,incoming,hz.2,walk_empty,mul_one]

theorem propagate_rate (h : c.Raw w S) (d : End) (hr : 0 < r)
    (hx : k+d.sign*r ∉ S) :
    HasDerivAt (fun s => c.propagate d S k (k+d.sign*s))
      (w.b k d.sign r 1 * c.propagate d S k (k+d.sign*r)) r := by
  have ht : ContinuousAt (fun s => k+d.sign*s) r :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  rw [propagate_open _ _ _ hx]
  apply (Rod.exterior_rate hr (h.rod _ hx) _).congr_of_eventuallyEq
  exact (ht.eventually (propagate_local h d k hx)).mono fun _ hz => hz.2

end Line

/-! ## Normalization of the paired boundary solution -/

namespace Line

/-- Incoming frame evaluated at the point where the arc meets the axis. -/
def endAt (c : Line) (d : End) (S : Finset ℝ) (k r : ℝ) :=
  c.propagate d S k (k+d.sign*r)

def paired (c : Line) (S : Finset ℝ) (k : ℝ) (C : Mat) (r : ℝ) :=
  c.endAt .left S k r * C * (c.endAt .right S k r)ᵀ

variable {c : Line} {w : Weyl} {S : Finset ℝ} {k r : ℝ}

def correctedPair (c : Line) (S : Finset ℝ) (k : ℝ) (C : Mat) (r : ℝ) :=
  c.boundary .left S k (k + -1*r) * C * (c.boundary .right S k (k + 1*r))ᵀ

theorem uncorrect (h : c.Raw w S) (hr : r ∉ Weyl.bad S k) (C : Mat) :
    c.correctedPair S k C r = c.collar.adjust k r (c.paired S k C r) := by
  obtain ⟨hl,hg⟩ := Weyl.regular_ends hr
  rw [correctedPair,boundary_open h _ _ hl,boundary_open h _ _ hg]
  simp only [paired,endAt,End.sign,Collar.adjust,transpose_mul,mul_assoc]

theorem paired_cont (h : c.Raw w S) (hk : k ∉ S) (C : Mat) :
    ContinuousOn (c.correctedPair S k C) (Ioi 0) := by
  intro r _
  have ht (d : End) : ContinuousAt (fun t => c.boundary d S k (k+d.sign*t)) r :=
    (boundary_cont h d hk _).comp
      (show ContinuousAt (fun r => k+d.sign*r) r from
        continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  exact ContinuousAt.continuousWithinAt
    (((ht .left).tendsto.mul_const C).mul (tr_limit (ht .right).tendsto))

theorem paired_rate (h : c.Raw w S) (k : ℝ) (C : Mat) :
    ∀ r > 0, r ∉ Weyl.bad S k →
      HasDerivAt (c.paired S k C) (w.B k r 1 (c.paired S k C r)) r := by
  intro r hr hx
  obtain ⟨hl,hu⟩ := Weyl.regular_ends hx
  exact pair_solution (propagate_rate h .left hr hl) (propagate_rate h .right hr hu) C

theorem correctedPair_rate (h : c.Raw w S) (k : ℝ) (C : Mat) :
    ∀ r > 0, r ∉ Weyl.bad S k →
      HasDerivAt (c.correctedPair S k C) (c.collar.rate w k r (c.correctedPair S k C r)) r := by
  intro r hr hx
  have hh := Weyl.regular_ends hx
  rw [uncorrect h hx]
  have he := Collar.adjusted_rate h.control (paired_rate h k C r hr hx)
    (fun e => hh.1 (e ▸ h.origin)) (fun e => hh.2 (e ▸ h.origin))
  apply he.congr_of_eventuallyEq
  exact ((End.left.interior hx).mono fun _ ht => uncorrect h ht.1 C)

theorem end_unit (h : c.Raw w S) (hk : k ∉ S) (hr : 0 < r) (d : End) :
    IsUnit (c.endAt d S k r).det := by
  rw [endAt,propagate_det h d hk,sub_add_cancel_left,isUnit_iff_ne_zero]
  cases d <;> simp [End.sign,hr.ne']

theorem realize (h : c.Raw w S) (hk : k ∉ S) (hr : 0 < r) (Z : Mat) :
    ∃ C, c.paired S k C r = Z := by
  refine ⟨(c.endAt .left S k r)⁻¹ * Z * ((c.endAt .right S k r)⁻¹)ᵀ,?_⟩
  rw [paired,← mul_assoc,← mul_assoc,mul_nonsing_inv _ (end_unit h hk hr .left),
    one_mul,mul_assoc,← transpose_mul,mul_nonsing_inv _ (end_unit h hk hr .right),
    transpose_one,mul_one]

/-- An arbitrarily chosen positive initial radius determines a constant pairing.
Uniqueness carries it through all larger exceptional radii to the flat end. -/
theorem Raw.trace_solution (h : c.Raw w S) (hk : k ∉ S) :
    ∃ u : ℝ → ℝ → Mat, (∀ᶠ r in 𝓝[>] 0, Flow.Along (w.A k r) 0 1 (u r)) ∧
      (∀ r > 0, u r 0 = w.g (r,k)) ∧ ∀ᶠ r in 𝓝[>] 0, ∃ C, u r 1 = c.paired S k C r ∧
        Tendsto (c.atInfinity k C) atTop (𝓝 End.flatPair) := by
  have hk' : k ≠ 0 := fun he => hk (he ▸ h.origin)
  obtain ⟨u,hu,hi,hc,hd⟩ := Collar.transfer h.control h.vac h.origin hk'
  have hh : (0:ℝ) ∉ Weyl.bad S k := by
    simpa [Weyl.bad,sub_eq_zero] using hk
  have inner : ∀ᶠ r in 𝓝[>] 0, 0 < r ∧ r ∉ Weyl.bad S k :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (((End.left.interior hh).mono fun _ hg => hg.1).filter_mono nhdsWithin_le_nhds)
  have outer : ∀ᶠ r in atTop, 0 < r ∧ r ∉ Weyl.bad S k :=
    (eventually_gt_atTop 0).and ((End.right.beyond (Weyl.bad S k)).mono fun _ hg => hg.1)
  refine ⟨u,inner.mono (fun _ g => hu _ g.1 g.2),hi,?_⟩
  filter_upwards [inner] with r hr
  obtain ⟨C,hC⟩ := realize h hk hr.1 (u r 1)
  have h₀ : c.collar.adjust k r (u r 1) = c.correctedPair S k C r := by
    rw [uncorrect h hr.2,hC]
  refine ⟨C,hC.symm,?_⟩
  · apply h.at_infinity (outer.mono fun _ g => hu _ g.1 g.2) hi
    filter_upwards [eventually_ge_atTop r,outer,
      (End.left.to_far k).eventually (propagate_far h .left k),
      (End.right.to_far k).eventually (propagate_far h .right k)] with s hsr hs hl hg
    have hm := Flow.matching (Collar.rate_bound h.control k) hc (paired_cont h hk C)
      hd (correctedPair_rate h k C) hr.1 h₀ hsr
    rw [uncorrect h hs.2] at hm
    simpa only [paired,endAt,hl,hg] using Collar.adjust_inj h.control k s hm

end Line

/-! ## A common angular offset has no effect on normalization -/

namespace Line

variable {c : Line} {w : Weyl} {S : Finset ℝ} {k : ℝ}

theorem Raw.drift_exists (h : c.Raw w S) (hk : k ∉ S) :
    ∃ p q f, c.Drift k p q f := by
  obtain ⟨_,_,_,ht⟩ := h.trace_solution hk
  obtain ⟨_,C,_,hc⟩ := ht.exists
  exact ⟨_,_,_,(h.readout hc).drift⟩

theorem Matches.unique {C : Mat} (h : Matches c k C) (hz : c.Drift k 0 0 0) : C = J := by
  obtain ⟨⟨hj,hi,hb,ha,hv,hw⟩,hu⟩ := h
  have hp := neg_eq_zero.mp (tendsto_nhds_unique hu.left hz.left)
  have hq := tendsto_nhds_unique hu.right hz.right
  have hf := neg_eq_zero.mp (tendsto_nhds_unique hu.angle hz.angle)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,hj,hi,hb,ha,hv,hw,hp,hq,hf]

/-- Once three additive constants have been fixed, every small-arc
pairing has the same value. Neither angular primitive separately
needs to have a limit at infinity. -/
theorem normalized_trace (h : c.Regular w S) (hk : k ∉ S) :
    ∃ u : ℝ → ℝ → Mat, (∀ᶠ r in 𝓝[>] 0, Flow.Along (w.A k r) 0 1 (u r)) ∧
      (∀ r > 0, u r 0 = w.g (r,k)) ∧ ∀ᶠ r in 𝓝[>] 0, u r 1 = c.paired S k J r := by
  obtain ⟨u,hu,hi,ht⟩ := h.toRaw.trace_solution hk
  refine ⟨u,hu,hi,?_⟩
  filter_upwards [ht] with r hr
  obtain ⟨C,he,hc⟩ := hr
  exact (h.toRaw.readout hc).unique (h.gauge k) ▸ he

end Line

end

end TruthMines.Results.WeylBlackLens
