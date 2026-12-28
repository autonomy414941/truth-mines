module

public import TruthMines.Results.WeylBlackLens.Correction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Continuous transport of the corrected pairing
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

section

theorem vary_pair {L R A B P Q v : ℝ → Mat}
    (hv : Flow.Along (fun s => pair (A s) (B s)) 0 1 v)
    (hp : ContinuousOn P (Icc 0 1)) (hq : ContinuousOn Q (Icc 0 1))
    (hl : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt P (L t * P t - P t * A t) t)
    (hr : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt Q (R t * Q t - Q t * B t) t) :
    Flow.Along (fun s => pair (L s) (R s)) 0 1 (fun t => P t * v t * (Q t)ᵀ) := by
  refine ⟨(hp.mul hv.cont).mul (fun s hs => tr_limit (hq s hs)),fun t ht => ?_⟩
  have h := ((hl t ht).hasDerivWithinAt.mul (hv.rate t ht)).mul
    (tr_rate (hr t ht)).hasDerivWithinAt
  convert h using 1
  simp only [pair_apply,transpose_sub,transpose_mul,Pi.mul_apply]
  noncomm_ring

namespace Collar

def initial (m : Collar) (w : Weyl) (k r : ℝ) :=
  m.Q k (r,k) * w.g (r,k) * (m.Q k (r,k))ᵀ

def start (m : Collar) (w : Weyl) (k r s : ℝ) :=
  pair (m.corrected w k (-1) r s) (m.corrected w k 1 r s)

def restore (m : Collar) (k : ℝ) (v : ℝ → ℝ → Mat) (r s : ℝ) :=
  m.P k (arc k (-1) r s) * v r s * (m.P k (arc k 1 r s))ᵀ

def adjust (m : Collar) (k r : ℝ) (Z : Mat) :=
  m.Q k (0,k + -1*r) * Z * (m.Q k (0,k + 1*r))ᵀ

variable {w : Weyl} {m : Collar} {S : Finset ℝ} {k σ r : ℝ}

theorem initial_cont (h : m.Regular w) (hw : w.Vacuum S) (k : ℝ) (hr : 0 < r) :
    ContinuousAt (m.initial w k) r := by
  have hp : ContinuousAt (fun r => (r,k)) r :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have hm : ContinuousAt (fun x => m.W (x,k)) r :=
    (h.interior (r,k) hr).1.continuousAt.tendsto.comp hp.tendsto
  have hq : ContinuousAt (fun r => m.Q k (r,k)) r :=
    tendsto_const_nhds.add (tendsto_const_nhds.smul (c := k⁻¹) hm.tendsto)
  have hg : ContinuousAt (fun x => w.g (x,k)) r :=
    (hw.gram (r,k) hr).continuousAt.tendsto.comp hp.tendsto
  exact (hq.mul hg).tendsto.mul (tr_limit hq.tendsto)

theorem restore_initial (h : m.Regular w) {v : ℝ → ℝ → Mat} (hr : 0 < r)
    (hi : v r 0 = m.initial w k r) : m.restore k v r 0 = w.g (r,k) := by
  have he := PQ h k (q := (r,k)) hr.le
  simp only [restore,hi,initial,equator,mul_assoc,← mul_assoc (m.P k (r,k))
    (m.Q k (r,k)),he,one_mul,← transpose_mul,transpose_one,mul_one]

theorem restore_terminal (h : m.Regular w) (v : ℝ → ℝ → Mat) (k r : ℝ) :
    m.adjust k r (m.restore k v r 1) = v r 1 := by
  simp only [restore,adjust,axisPoint,mul_assoc,
    ← mul_assoc (m.Q k _) (m.P k _),← transpose_mul,QP h _ (q := (0,_)) le_rfl,
    transpose_one,mul_one,one_mul]

theorem P_cont (h : m.Regular w) (hr : 0 < r) (hx : k+σ*r ≠ 0) :
    ContinuousOn (fun t => m.P k (arc k σ r t)) (Icc 0 1) := by
  intro s _
  have hp := arc_regular (S := {0}) hr (by simpa using hx) s
  have hc := h.cont _ hp.1 (by
    intro he
    rw [he] at hp
    exact hp.2 rfl (Finset.mem_singleton_self _))
  have ht := arc_limit k σ (tendsto_const_nhds (x := r))
    (show Tendsto id (𝓝[Icc 0 1] s) (𝓝 s) from tendsto_id.mono_left nhdsWithin_le_nhds)
  exact tendsto_const_nhds.sub (tendsto_const_nhds.smul (hc.tendsto.comp ht))

theorem family (h : m.Regular w) (hw : w.Vacuum S) (hs : 0 ∈ S) (hk : k ≠ 0) :
    ∃ u : ℝ → ℝ → Mat, (∀ r > 0, r ∉ Weyl.bad S k → Flow.Along (w.A k r) 0 1 (u r)) ∧
    (∀ r > 0, u r 0 = w.g (r,k)) ∧
    ContinuousOn (fun r => m.adjust k r (u r 1)) (Ioi 0) := by
  have ha : ∀ r > 0, ∀ t ∈ Icc (0:ℝ) 1, Tendsto (fun q : Plane => m.start w k q.1 q.2)
      (𝓝 r ×ˢ 𝓝[Icc 0 1] t) (𝓝 (m.start w k r t)) :=
    fun _ hr _ _ => pair_limit
      (corrected_limit h hw k _ hr tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds))
      (corrected_limit h hw k _ hr tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds))
  obtain ⟨v,hv,hi,hc⟩ := Flow.family ha (fun _ hr => initial_cont h hw k hr)
  refine ⟨m.restore k v,?_,fun r hr => restore_initial h hr (hi r hr),?_⟩
  · intro r hr hx
    obtain ⟨hl,hg⟩ := Weyl.regular_ends hx
    exact vary_pair (L := w.a k (-1) r) (R := w.a k 1 r)
      (A := m.corrected w k (-1) r) (B := m.corrected w k 1 r) (hv r hr)
      (P_cont h hr (show k+ -1*r ≠ 0 by rintro he; exact hl (he ▸ hs)))
      (P_cont h hr (show k+ 1*r ≠ 0 by rintro he; exact hg (he ▸ hs)))
      (fun _ ht => P_rate h hr hk (Or.inl rfl) ht.2.ne)
      (fun _ ht => P_rate h hr hk (Or.inr rfl) ht.2.ne)
  · simpa only [restore_terminal h] using hc

end Collar

end

/-! ## Radial evolution after subtracting the puncture current -/

namespace Collar

/-- The boundary gauge is constant away from the marked point. -/
theorem constant_axis {w : Weyl} {m : Collar} (h : m.Regular w) (k : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    ∀ᶠ z in 𝓝 x, m.Q k (0,z) = m.Q k (0,x) := by
  rcases lt_or_gt_of_ne hx with hl | hg
  · filter_upwards [eventually_lt_nhds hl] with z hz
    simp only [Q,h.axis,ite_eq_right hl.not_gt,ite_eq_right hz.not_gt]
  · filter_upwards [eventually_gt_nhds hg] with z hz
    simp only [Q,h.axis,ite_eq_left hg,ite_eq_left hz]

def sideRate (m : Collar) (w : Weyl) (k σ r : ℝ) :=
  m.Q k (0,k+σ*r) * w.b k σ r 1 * m.P k (0,k+σ*r)

def rate (m : Collar) (w : Weyl) (k r : ℝ) :=
  pair (m.sideRate w k (-1) r) (m.sideRate w k 1 r)

variable {w : Weyl} {m : Collar} {S : Finset ℝ} {k r : ℝ}

theorem original_rate (hw : w.Vacuum S) {u : ℝ → ℝ → Mat}
    (hu : ∀ r > 0, r ∉ Weyl.bad S k → Flow.Along (w.A k r) 0 1 (u r))
    (hi : ∀ r > 0, u r 0 = w.g (r,k)) (hr : 0 < r) (hx : r ∉ Weyl.bad S k) :
    HasDerivAt (fun x => u x 1) (w.B k r 1 (u r 1)) r := by
  have hg : ∀ᶠ p in 𝓝 r, p ∉ Weyl.bad S k :=
    (Weyl.bad S k).finite_toSet.isClosed.isOpen_compl.eventually_mem hx
  refine (Weyl.flat hw hr hx).derivative zero_le_one ?_ ?_
  · filter_upwards [hg,lt_mem_nhds hr] with p hp hp'
    exact hu p hp' hp
  · rw [hi _ hr]
    apply (Weyl.initial hw k hr).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with p hp
    exact hi p hp

theorem adjusted_rate (h : m.Regular w) {v : ℝ → Mat}
    (hu : HasDerivAt v (w.B k r 1 (v r)) r)
    (hl : k + -1*r ≠ 0) (hg : k + 1*r ≠ 0) :
    HasDerivAt (fun x => m.adjust k x (v x)) (m.rate w k r (m.adjust k r (v r))) r := by
  have ht (σ : ℝ) (he : k+σ*r ≠ 0) :
      ∀ᶠ x in 𝓝 r, m.Q k (0,k+σ*x) = m.Q k (0,k+σ*r) :=
    (show ContinuousAt (fun x => k+σ*x) r from
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually
        (constant_axis h k he)
  let L := m.Q k (0,k+ -1*r)
  let R := m.Q k (0,k+ 1*r)
  have hd : HasDerivAt (fun x => L * v x * Rᵀ) (m.rate w k r (m.adjust k r (v r))) r := by
    have he : Rᵀ * (m.P k (0,k+1*r))ᵀ = 1 := by
      rw [← transpose_mul,PQ h k le_rfl,transpose_one]
    have hf : m.P k (0,k+ -1*r) * L = 1 := PQ h k le_rfl
    have hd := (hu.const_mul L).mul_const Rᵀ
    convert hd using 1 <;> try rfl
    unfold L R at *
    rw [one_mul r] at he
    simp only [rate,sideRate,adjust,Weyl.B,pair_apply,transpose_mul,add_mul,mul_add,
      mul_assoc,← mul_assoc (m.P k (0,k+ -1*r)) (m.Q k (0,k+ -1*r)),hf,one_mul,
      ← mul_assoc (m.Q k (0,k+r))ᵀ (m.P k (0,k+r))ᵀ,he]
  apply hd.congr_of_eventuallyEq
  filter_upwards [ht _ hl,ht _ hg] with x ha hb
  rw [adjust,ha,hb]

theorem transfer (h : m.Regular w) (hw : w.Vacuum S) (hs : 0 ∈ S) (hk : k ≠ 0) :
    ∃ u : ℝ → ℝ → Mat, (∀ r > 0, r ∉ Weyl.bad S k → Flow.Along (w.A k r) 0 1 (u r)) ∧
    (∀ r > 0, u r 0 = w.g (r,k)) ∧
    ContinuousOn (fun r => m.adjust k r (u r 1)) (Ioi 0) ∧
    ∀ r > 0, r ∉ Weyl.bad S k → HasDerivAt (fun x => m.adjust k x (u x 1))
      (m.rate w k r (m.adjust k r (u r 1))) r := by
  obtain ⟨u,hu,hi,hc⟩ := family h hw hs hk
  refine ⟨u,hu,hi,hc,fun r hr hx => ?_⟩
  obtain ⟨hl,hg⟩ := Weyl.regular_ends hx
  apply adjusted_rate h (original_rate hw hu hi hr hx)
  · exact fun he => hl (he ▸ hs)
  · exact fun he => hg (he ▸ hs)

end Collar

/-! ## Uniqueness of the corrected radial trace -/

namespace Collar

variable {w : Weyl} {m : Collar} {k r : ℝ}

theorem side_bound (h : m.Regular w) (k σ : ℝ) {a : ℝ} (b : ℝ)
    (ha : 0 < a) : ∃ K, ∀ r ∈ Icc a b, ‖m.sideRate w k σ r‖ ≤ K := by
  let M := ‖(1:Mat)‖ + ‖k⁻¹‖ * ‖m.difference‖
  obtain ⟨D,hD⟩ := Weyl.bounded_side h.axisBound k σ (d := b) ha
  refine ⟨M * |D| * M, fun r hr => ?_⟩
  have ht : ‖m.W (0,k+σ*r)‖ ≤ ‖m.difference‖ := by
    rw [h.axis]
    split
    · exact le_rfl
    · simp
  have hm : 0 ≤ M := (norm_nonneg _).trans (Q_bound k ht)
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (P_bound k ht) (norm_nonneg _) ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (Q_bound k ht) ((hD r hr).trans (le_abs_self _))
      (norm_nonneg _) hm)
  · exact mul_nonneg hm (abs_nonneg _)

theorem rate_bound (h : m.Regular w) (k : ℝ) :
    ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K, ∀ r ∈ Icc a b, ‖m.rate w k r‖ ≤ K := by
  intro a b ha _
  obtain ⟨M,hM⟩ := side_bound h k (-1) b ha
  obtain ⟨N,hN⟩ := side_bound h k 1 b ha
  exact ⟨M+N, fun r hr => (pair_norm _ _).trans (add_le_add (hM r hr) (hN r hr))⟩

theorem adjust_inj (h : m.Regular w) (k r : ℝ) : Function.Injective (m.adjust k r) := by
  have he (Z : Mat) :
      m.P k (0,k+ -1*r) * m.adjust k r Z * (m.P k (0,k+1*r))ᵀ = Z := by
    rw [adjust,← mul_assoc,← mul_assoc,PQ h k le_rfl,one_mul,mul_assoc,← transpose_mul,
      PQ h k le_rfl,transpose_one,mul_one]
  exact fun X Y hh => (he X).symm.trans ((congrArg
    (fun Z => m.P k (0,k+ -1*r) * Z * (m.P k (0,k+1*r))ᵀ) hh).trans (he Y))

end Collar

end

end TruthMines.Results.WeylBlackLens
