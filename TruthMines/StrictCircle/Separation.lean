module

public import TruthMines.StrictCircle.Barrier
public import TruthMines.LexicographicSpectrum.Catalyst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separation in the finite graph semiring, followed by compactness
to obtain a single witness. At stage j the numerator is a multiple
of every positive integer up to j. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.FractionalSpectrum TruthMines.GraphSpectrum Filter Topology
namespace TruthMines.StrictCircle

open TruthMines.LexicographicSpectrum TruthMines.LexicographicSpectrum.FiniteGraphs

private theorem scale_value {G : Graph} (g : G.Small) (k : ℕ)
    {φ : Q → ℝ} {f : Graph → ℝ} (hf : Spectral Graph.Small f)
    (e : ∀ H (h : H.Small), f H = φ (cl H h)) :
    k * f G = φ (k * cl G g) := by
  have p := e ((Graph.clique k).prod G) ((Graph.small_clique k).prod g)
  rw [hf.mul (Graph.small_clique k) g, hf.norm, ← cl_mul (Graph.small_clique _) g, cl_nat] at p
  exact p

theorem uniform :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q : ℕ, 0 < p → 2*p < 5*q →
      ∃ f : Graph → ℝ, Spectral Graph.Small f ∧ f (fraction p q) + ε ≤ f (fraction 5 2) := by
  obtain ⟨d,hd,h⟩ := barrier
  have pd : (0:ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨1/d,by positivity,?_⟩
  intro p q hp hpq
  have g := small_fraction 5 2
  have t := small_fraction p q
  have nonempty : (Graph.clique 1).Maps (fraction p q) :=
    ⟨fun _ => (⟨0,hp⟩ : Fin p), fun x y e => (e.ne (Subsingleton.elim (α := Fin 1) x y)).elim⟩
  have avoid : Separation.Avoids (d * cl _ g) (((d+1 : ℕ) : Q) * cl _ t) order := by
    by_contra he
    have hy : order 1 (((d+1 : ℕ) : Q)*cl _ t) := by
      have hy₁ : order 1 (cl _ t) := nonempty
      have hy₂ : order 1 ((d+1 : ℕ) : Q) := by
        simpa using compat.plus (bottom (d : Q)) (compat.refl 1)
      simpa only [one_mul] using compat.times hy₂ hy₁
    obtain ⟨B,hB⟩ := amplify hy he d
    apply h p q hpq B
    intro n
    rw [← order_cl ((Graph.small_clique _).prod (g.power n))
      ((Graph.small_clique _).prod (t.power n)), ← cl_mul (Graph.small_clique _) (g.power n),
      ← cl_mul (Graph.small_clique _) (t.power n), cl_power, cl_power, cl_nat, cl_nat]
    push_cast
    simpa only [← mul_assoc, mul_pow, Nat.cast_add, Nat.cast_one] using hB n
  obtain ⟨f,φ,hf,eq,le⟩ := point avoid
  rw [← scale_value t _ hf eq,← scale_value g _ hf eq, Nat.cast_add, Nat.cast_one] at le
  have lb := hf.mono (Graph.small_clique 1) t nonempty
  rw [hf.norm,Nat.cast_one] at lb
  refine ⟨f,hf,?_⟩
  apply (mul_le_mul_iff_right₀ pd).mp
  rw [mul_add,mul_div_cancel₀ _ pd.ne']
  linarith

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

theorem common_point :
    ∃ (F : Graph → ℝ) (ε : ℝ), Spectral Graph.Small F ∧ 0 < ε ∧
      ∀ p q : ℕ, 0 < p → 2*p < 5*q → F (fraction p q) + ε ≤ F (fraction 5 2) := by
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

end TruthMines.StrictCircle
