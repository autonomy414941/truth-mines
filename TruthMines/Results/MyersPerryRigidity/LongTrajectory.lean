module
public import TruthMines.Results.MyersPerryRigidity.TrajectoryGluing
import Mathlib.Tactic.Linarith

/-! Compact containment on each bounded time interval suffices for completeness. -/

@[expose] public noncomputable section
open TruthMines.Core.Analysis.ODE
open scoped ContDiff
open Set Filter Topology
namespace TruthMines.Results.MyersPerryRigidity.Flow

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : X → X} {U K : Set X} {x : X} {a b t t₀ : ℝ}

variable {T : ℝ}

theorem spans.shorter (h : spans V U x a) (hb : b ≤ a) : spans V U x b := by
  obtain ⟨r,f,hr,hf,he⟩ := h
  exact ⟨r,f,hb.trans_lt hr,hf,he⟩

theorem System.spans_of_confined [CompleteSpace X] (d : System V U) (hT : 0 ≤ T) (hk : IsCompact K)
    (hi : K ⊆ U) (hh : confined V U x T K) : spans V U x T := by
  obtain ⟨δ,W,hδ,_,hw,hg⟩ := d.uniform hk hi
  have hs (y) (hy : y ∈ K) :
      ∃ g, solution V U g (Ioo (-δ) δ) ∧ g 0 = y := by
    have H (t) (ht : t ∈ Ioo (-δ) δ) := hg (show (t,y) ∈ Ioo (-δ) δ ×ˢ W from ⟨ht,hw hy⟩)
    exact ⟨fun t => run V U t y,fun t ht => ⟨(H t ht).2.2.2.1,(H t ht).2.2.1⟩,
      (H 0 ⟨neg_lt_zero.mpr hδ,hδ⟩).2.1⟩
  have h : ∀ n : ℕ, spans V U x (min (n*(δ/2)) T) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨g,hg,hg₀⟩ := hs _ hh.1
      exact ⟨δ,g,(min_le_left _ _).trans_lt (by simpa using hδ),hg,hg₀⟩
    | succ n ih =>
      apply (d.grow hh hs hδ (le_min (mul_nonneg (Nat.cast_nonneg n)
        (half_pos hδ).le) hT) (min_le_right _ _) ih).shorter
      rw [Nat.cast_succ,add_mul,one_mul,← min_add_add_right]
      exact min_le_min le_rfl (le_add_of_nonneg_right (half_pos hδ).le)
  obtain ⟨n,hn⟩ := exists_nat_gt (T/(δ/2))
  exact (h n).shorter (le_min ((div_lt_iff₀ (half_pos hδ)).mp hn).le le_rfl)

theorem System.canonical (d : System V U) (h : ∀ T : ℝ, 0 ≤ T → spans V U x T) :
    solution V U (fun t => run V U t x) univ ∧ run V U 0 x = x := by
  have he (t : ℝ) :
      (HasDerivAt (fun s => run V U s x) (V (run V U t x)) t ∧ run V U t x ∈ U) ∧
        run V U 0 x = x := by
    obtain ⟨r,f,hr,hf,h₀⟩ := h |t| (abs_nonneg t)
    have hi : 0 < r := (abs_nonneg t).trans_lt hr
    have heq : EqOn (fun s => run V U s x) f (Ioo (-r) r) :=
      fun _ hs => d.value hs hf h₀
    exact ⟨hf.replace isOpen_Ioo heq _ (abs_lt.mp hr),
      (heq (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hi,hi⟩)).trans h₀⟩
  exact ⟨fun t _ => (he t).1,(he 0).2⟩

theorem System.from_global (d : System V U) {f : ℝ → X} (hf : solution V U f univ)
    (he : f 0 = x) (t : ℝ) : run V U t x = f t :=
  d.value (r := |t|+1) (abs_lt.mp (lt_add_of_pos_right _ one_pos))
    (fun _ _ => hf _ (mem_univ _)) he

end TruthMines.Results.MyersPerryRigidity.Flow
