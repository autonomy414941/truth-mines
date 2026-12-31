module

public import TruthMines.Results.StrictCircle.Statement
import TruthMines.Results.StrictCircle.Separation
import TruthMines.Results.GraphCompleteness.Incomplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs for a left jump in the asymptotic spectrum at the pentagon

Answers Problem 7.1 of de Boer, Buys and Zuiddam (arXiv:2404.16763).
-/

noncomputable section

open scoped Classical
open Finset TruthMines.Results.FractionalSpectrum TruthMines.Core.Combinatorics.GraphSpectrum
  TruthMines.Results.GraphCompleteness Filter Topology

namespace TruthMines.Results.StrictCircle

private abbrev along : Filter ℕ := ↑(hyperfilter ℕ)

private theorem limit (f : ℕ → Graph → ℝ) (s : ∀ j, Spectral Graph.Small (f j)) :
    ∃ F : Graph → ℝ, Spectral Graph.Small F ∧
      ∀ G : Graph, G.Small → Tendsto (fun j => f j G) along (𝓝 (F G)) := by
  have e (G : Graph) : ∃ a : ℝ, G.Small → Tendsto (fun j => f j G) along (𝓝 a) := by
    by_cases h : G.Small
    · let : Finite G.V := h
      let : Fintype G.V := Fintype.ofFinite G.V
      let m := Fintype.card G.V
      have b (j) : f j G ∈ Set.Icc (0:ℝ) m :=
        ⟨(s j).nonneg h,((s j).mono h (Graph.small_clique m) (Graph.map_card G)).trans_eq
          ((s j).norm m)⟩
      obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := (0:ℝ)) (b := m)).ultrafilter_le_nhds'
        ((hyperfilter ℕ).map fun j => f j G)
        (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall b))
      rw [Ultrafilter.coe_map] at ha
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose F l using e
  refine ⟨F,?_,l⟩
  constructor
  · intro G h
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (l G h)
      (Filter.Eventually.of_forall fun j => (s j).nonneg h)
  · intro m
    exact tendsto_nhds_unique (l _ (Graph.small_clique m))
      (tendsto_const_nhds.congr (fun j => ((s j).norm m).symm))
  · intro G H g k p
    exact le_of_tendsto_of_tendsto (l _ g) (l _ k) (Filter.Eventually.of_forall fun j => (s j).mono g k p)
  · intro G H g k
    exact tendsto_nhds_unique (l _ (g.join k)) (((l _ g).add (l _ k)).congr
      (fun j => ((s j).add g k).symm))
  · intro G H g k
    exact tendsto_nhds_unique (l _ (g.prod k)) (((l _ g).mul (l _ k)).congr
      (fun j => ((s j).mul g k).symm))

public theorem common_point : Claim.common_point := by
  obtain ⟨ε,hε,u⟩ := uniform
  choose f s h using fun j => u (5*Nat.factorial j) (2*Nat.factorial j+1)
    (by have := Nat.factorial_pos j; positivity) (by omega)
  obtain ⟨F,hF,l⟩ := limit f s
  refine ⟨F,ε,hF,hε,?_⟩
  intro p q hp hpq
  apply le_of_tendsto_of_tendsto ((l _ (small_fraction p q)).add tendsto_const_nhds)
    (l _ (small_fraction 5 2))
  apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [eventually_ge_atTop p] with j hj
  obtain ⟨d,hd⟩ := Nat.dvd_factorial hp hj
  have pd : 0 < d := by
    have := Nat.factorial_pos j
    rw [hd] at this
    exact Nat.pos_of_mul_pos_left this
  have t := (s j).mono (small_fraction p q) (small_fraction _ _) (scale_fraction pd hpq)
  rw [mul_comm d p,← hd] at t
  exact (add_le_add_left t ε).trans (h j)

private theorem increasing : StrictMono parameters := by
  intro i j h
  have p : (i : ℝ) < j := by exact_mod_cast h
  unfold parameters
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem approach : Tendsto parameters atTop (𝓝 (5/2 : ℝ)) := by
  have h : Tendsto (fun n : ℕ => 2 * (2*(n:ℝ)+1)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have p := (tendsto_const_nhds (x := (5/2:ℝ))).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
  rw [sub_zero] at p
  apply p.congr
  intro n
  unfold parameters
  push_cast
  field_simp
  ring

/-- Left continuity fails even for strictly increasing parameters
and a fixed witness in the spectrum. Distance here is the supremum
over the infinite graph spectrum, which extends every finite point. -/
public theorem problem_7_1 : Claim.problem_7_1 := by
  obtain ⟨F,ε,hF,hε,h⟩ := common_point
  refine ⟨?_,increasing,approach,F,ε,hF,hε,?_⟩
  · intro n
    unfold parameters
    push_cast
    rw [le_div_iff₀ (by positivity),div_lt_div_iff₀ (by positivity) (by norm_num)]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  intro n
  have b := h (5*n+2) (2*n+1) (by omega) (by omega)
  have a := gap_le (small_fraction (5*n+2) (2*n+1)).eligible (small_fraction 5 2).eligible
    hF.upper_spectral
  rw [hF.upper_eq (small_fraction _ _),hF.upper_eq (small_fraction _ _),abs_sub_comm] at a
  exact ⟨by linarith,le_trans (by linarith) ((le_abs_self _).trans a)⟩

end TruthMines.Results.StrictCircle
