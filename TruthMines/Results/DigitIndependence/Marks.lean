module

public import TruthMines.Results.DigitIndependence.Models
public import TruthMines.Results.IndependentBases.Ordinary
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Compression
public import TruthMines.Core.Combinatorics.Words.FiniteAlphabet

/-!
# Selecting two marked occurrences of a repeated word

Start with a coincidence long enough to absorb one whole gap and the
length needed to recognize a mark. Advancing both occurrences by the
same amount preserves the requested suffix and marks both positions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.Combinatorics.Words TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

variable {a B n K : ℕ} {x : ℝ} {T : Type}

private theorem next_mark {z : T → ℚ} {P : ℕ → Prop}
    (h : MarkedUpdates (a : ℚ)⁻¹ (fun k => (k:ℚ)/a) (digit a x) B n z P)
    (h₀ : P 0) (hn : 0 < n) (i : ℕ) :
    ∃ j, P j ∧ i ≤ j ∧ j ≤ i+(B+2)*n := by
  induction i with
  | zero => exact ⟨0,h₀,le_rfl,by omega⟩
  | succ i ih =>
    obtain ⟨j,hj,hij,hj'⟩ := ih
    rcases hij.eq_or_lt with h'|h'
    · obtain ⟨_,_,_,v,_,hv,hv',_,hp,_⟩ := h.step j hj
      exact ⟨v,hp,by omega,by omega⟩
    exact ⟨j,hj,h',by omega⟩

private theorem after_skip {i j m : ℕ} {d : ℕ → ℤ}
    (he : block d n i = block d n j) {s : ℕ} (hm : s+m ≤ n) :
    block d m (i+s) = block d m (j+s) := by
  funext k
  simpa only [block,Nat.add_assoc] using congrFun he ⟨s+k.val,by omega⟩

private theorem marked_pair {z : T → ℚ} {P : ℕ → Prop}
    (h : MarkedUpdates (a : ℚ)⁻¹ (fun k => (k:ℚ)/a) (digit a x) B n z P)
    (h₀ : P 0) (hn : 0 < n) (ha : 1 < a) (hw : LinearBound a x K) (L : ℕ) :
    ∃ i j, P i ∧ P j ∧ i < j ∧ j ≤ (K*(L+B+6)+(B+2))*n ∧
      block (digit a x) (L*n) i = block (digit a x) (L*n) j := by
  obtain ⟨i,j,hij,hj,he⟩ := repeated_block (finite_digits ha x) (hw ((L+B+6)*n) (by positivity))
  obtain ⟨u,hu,hi,hu'⟩ := next_mark h h₀ hn i
  let s := u-i
  have hs : P (i+s) := by rwa [show i+s = u from Nat.add_sub_of_le hi]
  have hlen : s + 4*n ≤ (L+B+6)*n ∧ s + L*n ≤ (L+B+6)*n := by
    unfold s
    simp only [add_mul] at hu' ⊢
    omega
  refine ⟨i+s,j+s,hs,(h.same (after_skip he hlen.1)).mp hs,by omega,?_,after_skip he hlen.2⟩
  rw [add_mul,mul_assoc]
  unfold s
  omega

variable [Sampling] {z : T → ℕ → ℚ} {P : ℕ → ℕ → Prop}

structure Reading (a : ℕ) (x : ℝ) (B : ℕ) (z : T → ℕ → ℚ) (P : ℕ → ℕ → Prop) : Prop where
  base : 1 < a
  moderate : ∀ i, Moderate (z i)
  plan : ∀ᶠ n in along, P n 0 ∧ MarkedUpdates (a : ℚ)⁻¹ (fun k => (k:ℚ)/a)
    (digit a x) B n (fun i => z i n) (P n)

theorem reading (ha : 1 < a) (hw : ∀ᶠ n in along, complexity a x (4*n) ≤ B*n) :
    ∃ (T : Type) (_ : Fintype T) (z : T → ℕ → ℚ) (P : ℕ → ℕ → Prop), Reading a x B z P := by
  have hd := finite_digits ha x
  have hα : ∀ k : ℕ, 0 < k → (a : ℚ)⁻¹ ^ k ≠ 1 :=
    fun k hk => (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀
      (by exact_mod_cast ha)) hk.ne').ne
  obtain ⟨C,hC,h₂,hb,hc⟩ := chunk_height (a : ℚ)⁻¹ (fun k => (k:ℚ)/a) hd
  have ht := (((eventually_gt_atTop 0).filter_mono along_le).and hw).mono fun n hn =>
    compress_marked (fun _ => Set.mem_range_self _) ⟨hC,h₂,hb,hc⟩ hα hd hn.1 hn.2
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp ht
  choose! z P hz h₀ hstep using hs'
  let : Fintype (Set.range (digit a x)) := hd.fintype
  refine ⟨Key (digit a x) B,inferInstance,fun i n => z n i,P,ha,fun i => ?_,
    (show ∀ᶠ n in along, n ∈ s from hs).mono fun n hn => ⟨h₀ n hn,hstep n hn⟩⟩
  refine moderate_iff.mpr ⟨(6 + (B+1 : ℝ))*C+1,by positivity,?_⟩
  filter_upwards [hs] with n hn
  rw [add_mul _ 1,one_mul]
  exact (hz n hn i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem Reading.reach (h : Reading a x B z P) (L : ℕ) :
    ∃ i : ℕ → ℕ, ∀ᶠ n in along, P n (i n) ∧ L*n ≤ i n ∧ i n ≤ (L+(B+2))*n := by
  have ht := (h.plan.and ((eventually_gt_atTop 0).filter_mono along_le)).mono fun n hn =>
    next_mark hn.1.2 hn.1.1 hn.2 (L*n)
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp ht
  choose! i hi hl hu using hs'
  exact ⟨i,(show ∀ᶠ n in along, n ∈ s from hs).mono fun n hn => ⟨hi n hn,hl n hn,by rw [add_mul]; exact hu n hn⟩⟩

theorem Reading.pair (h : Reading a x B z P) (hw : LinearBound a x K) (L : ℕ) :
    ∃ (i j : ℕ → ℕ) (M : ℕ), ∀ᶠ n in along, P n (i n) ∧ P n (j n) ∧ i n < j n ∧
      j n ≤ M*n ∧ block (digit a x) (L*n) (i n) = block (digit a x) (L*n) (j n) := by
  have ht := (h.plan.and ((eventually_gt_atTop 0).filter_mono along_le)).mono fun n hn =>
    marked_pair hn.1.2 hn.1.1 hn.2 h.base hw L
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp ht
  choose! i j hi hj hij hu he using hs'
  exact ⟨i,j,K*(L+B+6)+(B+2),(show ∀ᶠ n in along, n ∈ s from hs).mono fun n hn => ⟨hi n hn,hj n hn,hij n hn,hu n hn,he n hn⟩⟩

end TruthMines.DigitIndependence
