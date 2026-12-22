module

public import TruthMines.CliqueGeometrySplitting.Defs
public import TruthMines.CliqueGeometrySplitting.ListProgress
public import Mathlib.Data.Finset.Powerset

/-!
# Decoupled 3-Pin Naive-Refinement Splitting for Non-Uniform Point-Regular Clique Geometries

Parameter-explicit naive 1-dimensional color-refinement splitting for point-regular partial linear
spaces (clique geometries) with **arbitrary non-uniform line sizes** `|ℓ| ≥ t_min ≥ 2 m^2 + 3` and
`m ≥ 3` lines per vertex:

* Unlike uniform nets or Steiner 2-designs (where all lines have identical size `t`, so a uniform
  random edge samples lines uniformly and vertices uniformly simultaneously; cf. Novotný,
  `arXiv:2612.29404`, §§3–4), general partial linear spaces and multi-type clique geometries can
  have unequal line sizes `t_1 < t_2 < ...`, where random-edge sampling biases lines by `|ℓ|^2`
  while uniform-line sampling biases vertices.
* Decoupling the restriction pin `y₀ ~ Unif(V)` (with uniform label `|V| / t_min` on lines through
  `y₀`) from the transfer pins `(x₀, x₁)` identifying a uniformly random line `ℓ₀ ~ Unif(lines)`,
  together with the universal partial-linear-space incidence lower bound
  `1 + (m - 1) |ℓ| ≤ |lines|` and `η = (m - 2) / |lines|`, eliminates all upper-bound dependence on
  `t_max = max_{ℓ ∈ lines} |ℓ|`, proving discrete splitting within
  `cliqueGeomPinBound |V| t_min = 3 * (⌊64 B^4 ln(2 B |V|^3)⌋ + 1)` individualizations where
  `B = max(3, 9 |V| / (2 t_min^2))`. This general bound is `O((1 + |V| / t_min^2)^4 log |V|)`
  (scaling with `(|V| / t_min^2)^4` when `t_min` is small relative to `√|V|`, e.g. on disconnected
  unions of bounded components, and specializing to `O(log |V|)` in the dense-line regime
  `t_min = Ω(√|V|)`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CliqueGeometrySplitting

open scoped BigOperators

/-! ## Point-Regular Partial Linear Spaces (Clique Geometries) -/

/-- A point-regular clique geometry (collinearity graph of a point-regular partial linear space)
on a simple graph `G` with `m` lines through every vertex and minimum line size `t_min`, allowing
arbitrary non-uniform line sizes across `lines`:
* every line has size at least `t_min`,
* any two distinct lines intersect in at most one vertex (`pair_inter_le_one`),
* two distinct vertices are adjacent in `G` if and only if they lie on a common line
  (`adj_iff_mem_line`), and
* every vertex lies on exactly `m` lines (`point_deg`). -/
structure PointRegularCliqueGeometry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m t_min : ℕ) where
  lines : Finset (Finset V)
  line_card_ge : ∀ ℓ ∈ lines, t_min ≤ ℓ.card
  pair_inter_le_one : ∀ ⦃ℓ₁ ℓ₂ : Finset V⦄, ℓ₁ ∈ lines → ℓ₂ ∈ lines → ℓ₁ ≠ ℓ₂ →
    (ℓ₁ ∩ ℓ₂).card ≤ 1
  adj_iff_mem_line : ∀ ⦃u v : V⦄, u ≠ v →
    (G.Adj u v ↔ ∃ ℓ ∈ lines, u ∈ ℓ ∧ v ∈ ℓ)
  point_deg : ∀ u : V, (lines.filter (fun ℓ => u ∈ ℓ)).card = m

namespace PointRegularCliqueGeometry

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {m t_min : ℕ}
variable (geom : PointRegularCliqueGeometry G m t_min)

/-- The set `ℒ(u)` of lines in `geom.lines` passing through `u`. -/
def linesThrough (u : V) : Finset (Finset V) :=
  geom.lines.filter (fun ℓ => u ∈ ℓ)

lemma mem_linesThrough_iff {u : V} {ℓ : Finset V} :
    ℓ ∈ geom.linesThrough u ↔ ℓ ∈ geom.lines ∧ u ∈ ℓ :=
  Finset.mem_filter

lemma card_linesThrough (u : V) : (geom.linesThrough u).card = m :=
  geom.point_deg u

lemma eq_of_mem_of_mem {ℓ₁ ℓ₂ : Finset V} (h₁ : ℓ₁ ∈ geom.lines) (h₂ : ℓ₂ ∈ geom.lines)
    {u v : V} (hne : u ≠ v) (hu₁ : u ∈ ℓ₁) (hv₁ : v ∈ ℓ₁) (hu₂ : u ∈ ℓ₂) (hv₂ : v ∈ ℓ₂) :
    ℓ₁ = ℓ₂ := by
  by_contra hneL
  have hle := geom.pair_inter_le_one h₁ h₂ hneL
  have hsub : ({u, v} : Finset V) ⊆ ℓ₁ ∩ ℓ₂ := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.2 ⟨hu₁, hu₂⟩
    · exact Finset.mem_inter.2 ⟨hv₁, hv₂⟩
  have hcard : 2 ≤ (ℓ₁ ∩ ℓ₂).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  omega

/-- The unique line of `geom` containing two adjacent vertices `u` and `v`. -/
noncomputable def lineOfAdj {u v : V} (hAdj : G.Adj u v) : Finset V :=
  Classical.choose ((geom.adj_iff_mem_line hAdj.ne).1 hAdj)

lemma lineOfAdj_spec {u v : V} (hAdj : G.Adj u v) :
    geom.lineOfAdj hAdj ∈ geom.lines ∧ u ∈ geom.lineOfAdj hAdj ∧ v ∈ geom.lineOfAdj hAdj :=
  Classical.choose_spec ((geom.adj_iff_mem_line hAdj.ne).1 hAdj)

lemma lineOfAdj_mem {u v : V} (hAdj : G.Adj u v) : geom.lineOfAdj hAdj ∈ geom.lines :=
  (geom.lineOfAdj_spec hAdj).1

lemma left_mem_lineOfAdj {u v : V} (hAdj : G.Adj u v) : u ∈ geom.lineOfAdj hAdj :=
  (geom.lineOfAdj_spec hAdj).2.1

lemma right_mem_lineOfAdj {u v : V} (hAdj : G.Adj u v) : v ∈ geom.lineOfAdj hAdj :=
  (geom.lineOfAdj_spec hAdj).2.2

lemma lineOfAdj_unique {u v : V} (hAdj : G.Adj u v) {ℓ : Finset V}
    (hℓ : ℓ ∈ geom.lines) (hu : u ∈ ℓ) (hv : v ∈ ℓ) :
    ℓ = geom.lineOfAdj hAdj :=
  geom.eq_of_mem_of_mem hℓ (geom.lineOfAdj_mem hAdj) hAdj.ne hu hv
    (geom.left_mem_lineOfAdj hAdj) (geom.right_mem_lineOfAdj hAdj)

lemma linesThrough_inter_eq_of_adj {u v : V} (hAdj : G.Adj u v) :
    geom.linesThrough u ∩ geom.linesThrough v = {geom.lineOfAdj hAdj} := by
  ext ℓ
  simp only [Finset.mem_inter, mem_linesThrough_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hℓ, hu⟩, ⟨_, hv⟩⟩
    exact geom.lineOfAdj_unique hAdj hℓ hu hv
  · rintro rfl
    exact ⟨⟨geom.lineOfAdj_mem hAdj, geom.left_mem_lineOfAdj hAdj⟩,
      ⟨geom.lineOfAdj_mem hAdj, geom.right_mem_lineOfAdj hAdj⟩⟩

lemma linesThrough_inter_eq_empty_of_not_adj {u v : V} (hne : u ≠ v) (hNotAdj : ¬ G.Adj u v) :
    geom.linesThrough u ∩ geom.linesThrough v = ∅ := by
  ext ℓ
  simp only [Finset.mem_inter, mem_linesThrough_iff, Finset.notMem_empty, iff_false]
  rintro ⟨⟨hℓ, hu⟩, ⟨_, hv⟩⟩
  exact hNotAdj ((geom.adj_iff_mem_line hne).2 ⟨ℓ, hℓ, hu, hv⟩)

lemma card_linesThrough_inter_le_one {u v : V} (hne : u ≠ v) :
    (geom.linesThrough u ∩ geom.linesThrough v).card ≤ 1 := by
  by_cases hAdj : G.Adj u v
  · rw [geom.linesThrough_inter_eq_of_adj hAdj, Finset.card_singleton]
  · rw [geom.linesThrough_inter_eq_empty_of_not_adj hne hAdj, Finset.card_empty]
    exact Nat.zero_le 1

/-! ### Common-Neighbor and Incidence Bounds -/

lemma card_neighbors_on_line_le [DecidableRel G.Adj] {ℓ : Finset V} (hℓ : ℓ ∈ geom.lines)
    {f : V} (hf : f ∉ ℓ) :
    (G.neighborFinset f ∩ ℓ).card ≤ m := by
  classical
  have hinj : ∀ v₁ ∈ G.neighborFinset f ∩ ℓ, ∀ v₂ ∈ G.neighborFinset f ∩ ℓ,
      (if h : G.Adj f v₁ then geom.lineOfAdj h else ∅) =
        (if h : G.Adj f v₂ then geom.lineOfAdj h else ∅) → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ hEq
    rcases Finset.mem_inter.1 hv₁ with ⟨hNv₁, hv₁ℓ⟩
    rcases Finset.mem_inter.1 hv₂ with ⟨hNv₂, hv₂ℓ⟩
    have hAdj₁ : G.Adj f v₁ := (G.mem_neighborFinset f v₁).1 hNv₁
    have hAdj₂ : G.Adj f v₂ := (G.mem_neighborFinset f v₂).1 hNv₂
    simp only [hAdj₁, hAdj₂, ↓reduceDIte] at hEq
    by_contra hne
    have hneL : geom.lineOfAdj hAdj₁ ≠ ℓ := by
      intro hL
      apply hf
      rw [← hL]
      exact geom.left_mem_lineOfAdj hAdj₁
    have hv₂_in₁ : v₂ ∈ geom.lineOfAdj hAdj₁ := by
      rw [hEq]
      exact geom.right_mem_lineOfAdj hAdj₂
    have hSame := geom.eq_of_mem_of_mem (geom.lineOfAdj_mem hAdj₁) hℓ hne
      (geom.right_mem_lineOfAdj hAdj₁) hv₂_in₁ hv₁ℓ hv₂ℓ
    exact hneL hSame
  have hmaps : ∀ v ∈ G.neighborFinset f ∩ ℓ,
      (if h : G.Adj f v then geom.lineOfAdj h else ∅) ∈ geom.linesThrough f := by
    intro v hv
    have hAdj : G.Adj f v := (G.mem_neighborFinset f v).1 (Finset.mem_inter.1 hv).1
    simp only [hAdj, ↓reduceDIte, mem_linesThrough_iff]
    exact ⟨geom.lineOfAdj_mem hAdj, geom.left_mem_lineOfAdj hAdj⟩
  calc
    (G.neighborFinset f ∩ ℓ).card ≤ (geom.linesThrough f).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    _ = m := geom.card_linesThrough f

lemma card_off_line_common_neighbors_le [DecidableRel G.Adj] {ℓ : Finset V} (hℓ : ℓ ∈ geom.lines)
    {u v : V} (hu : u ∈ ℓ) (hv : v ∈ ℓ) (hne : u ≠ v) :
    ((G.neighborFinset u ∩ G.neighborFinset v) \ ℓ).card ≤ (m - 1) ^ 2 := by
  classical
  let S := (G.neighborFinset u ∩ G.neighborFinset v) \ ℓ
  let P := ((geom.linesThrough u).erase ℓ) ×ˢ ((geom.linesThrough v).erase ℓ)
  let φ : V → Finset V × Finset V := fun w =>
    (if h : G.Adj u w then geom.lineOfAdj h else ∅,
     if h : G.Adj v w then geom.lineOfAdj h else ∅)
  have hmaps : ∀ w ∈ S, φ w ∈ P := by
    intro w hw
    rcases Finset.mem_sdiff.1 hw with ⟨hwN, hwNot⟩
    rcases Finset.mem_inter.1 hwN with ⟨huwN, hvwN⟩
    have huw : G.Adj u w := (G.mem_neighborFinset u w).1 huwN
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).1 hvwN
    dsimp [φ, P]
    simp only [huw, hvw, ↓reduceDIte, Finset.mem_product, Finset.mem_erase, mem_linesThrough_iff]
    refine ⟨⟨?_, geom.lineOfAdj_mem huw, geom.left_mem_lineOfAdj huw⟩,
      ⟨?_, geom.lineOfAdj_mem hvw, geom.left_mem_lineOfAdj hvw⟩⟩
    · intro hEq
      exact hwNot (hEq ▸ geom.right_mem_lineOfAdj huw)
    · intro hEq
      exact hwNot (hEq ▸ geom.right_mem_lineOfAdj hvw)
  have hinj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, φ w₁ = φ w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rcases Finset.mem_sdiff.1 hw₁ with ⟨hw₁N, hw₁Not⟩
    rcases Finset.mem_inter.1 hw₁N with ⟨huw₁N, hvw₁N⟩
    rcases Finset.mem_sdiff.1 hw₂ with ⟨hw₂N, _⟩
    rcases Finset.mem_inter.1 hw₂N with ⟨huw₂N, hvw₂N⟩
    have huw₁ : G.Adj u w₁ := (G.mem_neighborFinset u w₁).1 huw₁N
    have hvw₁ : G.Adj v w₁ := (G.mem_neighborFinset v w₁).1 hvw₁N
    have huw₂ : G.Adj u w₂ := (G.mem_neighborFinset u w₂).1 huw₂N
    have hvw₂ : G.Adj v w₂ := (G.mem_neighborFinset v w₂).1 hvw₂N
    dsimp [φ] at hEq
    simp only [huw₁, hvw₁, huw₂, hvw₂, ↓reduceDIte, Prod.mk.injEq] at hEq
    by_contra hneW
    have hL_eq : geom.lineOfAdj huw₁ = geom.lineOfAdj hvw₁ := by
      refine geom.eq_of_mem_of_mem (geom.lineOfAdj_mem huw₁) (geom.lineOfAdj_mem hvw₁) hneW
        (geom.right_mem_lineOfAdj huw₁) ?_ (geom.right_mem_lineOfAdj hvw₁) ?_
      · rw [hEq.1]; exact geom.right_mem_lineOfAdj huw₂
      · rw [hEq.2]; exact geom.right_mem_lineOfAdj hvw₂
    have hv_in : v ∈ geom.lineOfAdj huw₁ := by
      rw [hL_eq]; exact geom.left_mem_lineOfAdj hvw₁
    have hL_is_ℓ : geom.lineOfAdj huw₁ = ℓ :=
      geom.eq_of_mem_of_mem (geom.lineOfAdj_mem huw₁) hℓ hne
        (geom.left_mem_lineOfAdj huw₁) hv_in hu hv
    exact hw₁Not (hL_is_ℓ ▸ geom.right_mem_lineOfAdj huw₁)
  calc
    S.card ≤ P.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ = ((geom.linesThrough u).erase ℓ).card * ((geom.linesThrough v).erase ℓ).card :=
      Finset.card_product _ _
    _ = (m - 1) ^ 2 := by
      have huM : ℓ ∈ geom.linesThrough u := (geom.mem_linesThrough_iff).2 ⟨hℓ, hu⟩
      have hvM : ℓ ∈ geom.linesThrough v := (geom.mem_linesThrough_iff).2 ⟨hℓ, hv⟩
      rw [Finset.card_erase_of_mem huM, Finset.card_erase_of_mem hvM,
        geom.card_linesThrough u, geom.card_linesThrough v, sq]


/-- Universal partial-linear-space incidence lower bound `1 + (m - 1) |ℓ| ≤ |lines|`. -/
theorem one_add_mul_card_le_lines_card {ℓ : Finset V} (hℓ : ℓ ∈ geom.lines) :
    1 + (m - 1) * ℓ.card ≤ geom.lines.card := by
  classical
  let meetLines := ℓ.biUnion (fun u => (geom.linesThrough u).erase ℓ)
  have hdisj_self : ℓ ∉ meetLines := by
    intro hmem
    rcases Finset.mem_biUnion.1 hmem with ⟨u, _, huL⟩
    exact (Finset.mem_erase.1 huL).1 rfl
  have hsub : insert ℓ meetLines ⊆ geom.lines := by
    intro ℓ' hℓ'
    rcases Finset.mem_insert.1 hℓ' with rfl | hmem
    · exact hℓ
    · rcases Finset.mem_biUnion.1 hmem with ⟨u, _, huL⟩
      exact ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 huL).2).1
  have hpdisj : Set.PairwiseDisjoint (ℓ : Set V) (fun u => (geom.linesThrough u).erase ℓ) := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint ((geom.linesThrough u₁).erase ℓ) ((geom.linesThrough u₂).erase ℓ)
    rw [Finset.disjoint_left]
    intro ℓ' h₁ h₂
    have hneL : ℓ' ≠ ℓ := (Finset.mem_erase.1 h₁).1
    have hℓ' : ℓ' ∈ geom.lines := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 h₁).2).1
    have hu₁' : u₁ ∈ ℓ' := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 h₁).2).2
    have hu₂' : u₂ ∈ ℓ' := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 h₂).2).2
    exact hneL (geom.eq_of_mem_of_mem hℓ' hℓ hne hu₁' hu₂' hu₁ hu₂)
  have hmeet_card : meetLines.card = (m - 1) * ℓ.card := by
    dsimp [meetLines]
    rw [Finset.card_biUnion hpdisj]
    have hterm : ∀ u ∈ ℓ, ((geom.linesThrough u).erase ℓ).card = m - 1 := by
      intro u hu
      rw [Finset.card_erase_of_mem ((geom.mem_linesThrough_iff).2 ⟨hℓ, hu⟩), geom.card_linesThrough u]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    1 + (m - 1) * ℓ.card = 1 + meetLines.card := by rw [hmeet_card]
    _ = (insert ℓ meetLines).card := by rw [Finset.card_insert_of_notMem hdisj_self]; omega
    _ ≤ geom.lines.card := Finset.card_le_card hsub

/-- Double counting point-line incidences gives `∑_{ℓ ∈ lines} |ℓ| = |V| * m`. -/
theorem sum_line_card_eq : ∑ ℓ ∈ geom.lines, ℓ.card = Fintype.card V * m := by
  classical
  calc
    ∑ ℓ ∈ geom.lines, ℓ.card
        = ∑ ℓ ∈ geom.lines, ∑ u : V, (if u ∈ ℓ then 1 else 0) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          simp
    _ = ∑ u : V, ∑ ℓ ∈ geom.lines, (if u ∈ ℓ then 1 else 0) := Finset.sum_comm
    _ = ∑ u : V, (geom.linesThrough u).card := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [linesThrough]
      simp
    _ = Fintype.card V * m := by
      simp [geom.card_linesThrough]

lemma lines_card_mul_tmin_le : geom.lines.card * t_min ≤ Fintype.card V * m := by
  calc
    geom.lines.card * t_min = ∑ _ℓ ∈ geom.lines, t_min := by simp
    _ ≤ ∑ ℓ ∈ geom.lines, ℓ.card := Finset.sum_le_sum fun ℓ hℓ => geom.line_card_ge ℓ hℓ
    _ = Fintype.card V * m := geom.sum_line_card_eq

lemma lines_nonempty (geom : PointRegularCliqueGeometry G m t_min) (hV : Nonempty V) (hm : 1 ≤ m) :
    geom.lines.Nonempty := by
  obtain ⟨u₀⟩ := hV
  have hpos : 0 < (geom.linesThrough u₀).card := by
    rw [geom.card_linesThrough u₀]; omega
  rcases Finset.card_pos.1 hpos with ⟨ℓ₀, hℓ₀⟩
  exact ⟨ℓ₀, ((geom.mem_linesThrough_iff).1 hℓ₀).1⟩

lemma lines_card_lt_card_V (geom : PointRegularCliqueGeometry G m t_min) (hV : Nonempty V)
    (hm : 3 ≤ m) (ht : 2 * m ^ 2 + 3 ≤ t_min) :
    geom.lines.card < Fintype.card V := by
  have hne := geom.lines_nonempty hV (by omega)
  have hLpos : 1 ≤ geom.lines.card := Finset.one_le_card.2 hne
  have hmul := geom.lines_card_mul_tmin_le
  have hmt : m < t_min := by nlinarith
  have hlt : geom.lines.card * m < geom.lines.card * t_min :=
    Nat.mul_lt_mul_of_pos_left hmt (by omega)
  have : geom.lines.card * m < Fintype.card V * m := lt_of_lt_of_le hlt hmul
  exact (Nat.mul_lt_mul_right (by omega)).1 this

lemma two_tmin_sq_lt_three_card_V (geom : PointRegularCliqueGeometry G m t_min) (hV : Nonempty V)
    (hm : 3 ≤ m) (ht : 2 * m ^ 2 + 3 ≤ t_min) :
    2 * t_min ^ 2 < 3 * Fintype.card V := by
  rcases geom.lines_nonempty hV (by omega) with ⟨ℓ₀, hℓ₀⟩
  have h1 := geom.one_add_mul_card_le_lines_card hℓ₀
  have h2 := geom.line_card_ge ℓ₀ hℓ₀
  have h3 := geom.lines_card_mul_tmin_le
  have h4 : (1 + (m - 1) * t_min) * t_min ≤ Fintype.card V * m := by
    calc
      (1 + (m - 1) * t_min) * t_min ≤ (1 + (m - 1) * ℓ₀.card) * t_min :=
        Nat.mul_le_mul_right t_min (Nat.add_le_add_left (Nat.mul_le_mul_left (m - 1) h2) 1)
      _ ≤ geom.lines.card * t_min := Nat.mul_le_mul_right t_min h1
      _ ≤ Fintype.card V * m := h3
  have ht_pos : 21 ≤ t_min := by nlinarith
  have hm_sub : 2 * m ≤ 3 * (m - 1) := by omega
  have h5 : 2 * m * t_min ^ 2 < 3 * ((1 + (m - 1) * t_min) * t_min) := by
    have : 2 * m * t_min ^ 2 ≤ 3 * (m - 1) * t_min ^ 2 := by
      have := Nat.mul_le_mul_right (t_min ^ 2) hm_sub
      linarith
    nlinarith
  have h6 : 2 * m * t_min ^ 2 < (3 * Fintype.card V) * m := by linarith
  have h6' : (2 * t_min ^ 2) * m < (3 * Fintype.card V) * m := by linarith
  exact (Nat.mul_lt_mul_right (by omega)).1 h6'

/-! ### Readable and Visible Sets of Lines Under 1-Dimensional Refinement -/

/-- A set `T` of lines is readable in `χ` if `|T ∩ ℒ(u)|` depends only on `χ u`. -/
def IsLineSetReadable {α : Type*} (χ : V → α) (T : Finset (Finset V)) : Prop :=
  ∀ u v : V, χ u = χ v → (T ∩ geom.linesThrough u).card = (T ∩ geom.linesThrough v).card

/-- A set `T` of lines is visible in `χ` if `T` is readable and `T ∩ ℒ(x₀)` is readable for every
singleton vertex `x₀`. -/
def IsLineSetVisible {α : Type*} (χ : V → α) (T : Finset (Finset V)) : Prop :=
  geom.IsLineSetReadable χ T ∧
    ∀ x₀ : V, IsSingleton χ x₀ → geom.IsLineSetReadable χ (T ∩ geom.linesThrough x₀)

lemma isLineSetReadable_empty {α : Type*} (χ : V → α) :
    geom.IsLineSetReadable χ ∅ := by
  intro u v _
  simp

lemma isLineSetReadable_sdiff {α : Type*} {χ : V → α} {T T' : Finset (Finset V)}
    (hSub : T' ⊆ T) (hT : geom.IsLineSetReadable χ T) (hT' : geom.IsLineSetReadable χ T') :
    geom.IsLineSetReadable χ (T \ T') := by
  intro u v huv
  have h1 : (T' ∩ geom.linesThrough u) ⊆ (T ∩ geom.linesThrough u) :=
    Finset.inter_subset_inter hSub (Finset.Subset.refl _)
  have h2 : (T' ∩ geom.linesThrough v) ⊆ (T ∩ geom.linesThrough v) :=
    Finset.inter_subset_inter hSub (Finset.Subset.refl _)
  have heq1 : ((T \ T') ∩ geom.linesThrough u) =
      (T ∩ geom.linesThrough u) \ (T' ∩ geom.linesThrough u) := by
    ext ℓ; simp [and_assoc]; tauto
  have heq2 : ((T \ T') ∩ geom.linesThrough v) =
      (T ∩ geom.linesThrough v) \ (T' ∩ geom.linesThrough v) := by
    ext ℓ; simp [and_assoc]; tauto
  rw [heq1, heq2, Finset.card_sdiff, Finset.inter_eq_left.2 h1,
    Finset.card_sdiff, Finset.inter_eq_left.2 h2, hT u v huv, hT' u v huv]

lemma isLineSetReadable_singleton_iff {α : Type*} {χ : V → α} {ℓ : Finset V}
    (hℓ : ℓ ∈ geom.lines) :
    geom.IsLineSetReadable χ {ℓ} ↔ IsVisible χ ℓ := by
  have hcard : ∀ w : V, (({ℓ} : Finset (Finset V)) ∩ geom.linesThrough w).card =
      if w ∈ ℓ then 1 else 0 := by
    intro w
    by_cases hw : w ∈ ℓ
    · have : ({ℓ} : Finset (Finset V)) ∩ geom.linesThrough w = {ℓ} := by
        ext ℓ'; simp [mem_linesThrough_iff, hℓ, hw]
      simp [this, hw]
    · have : ({ℓ} : Finset (Finset V)) ∩ geom.linesThrough w = ∅ := by
        ext ℓ'; simp [mem_linesThrough_iff, hw]
      simp [this, hw]
  constructor
  · intro hRead u v huv
    have hEq := hRead u v huv
    rw [hcard u, hcard v] at hEq
    by_cases hu : u ∈ ℓ <;> by_cases hv : v ∈ ℓ <;> simp [hu, hv] at hEq ⊢
  · intro hVis u v huv
    rw [hcard u, hcard v]
    by_cases hu : u ∈ ℓ
    · have hv : v ∈ ℓ := (hVis u v huv).1 hu
      simp [hu, hv]
    · have hv : v ∉ ℓ := fun h => hu ((hVis u v huv).2 h)
      simp [hu, hv]

lemma isLineSetReadable_linesThrough_of_isSingleton [DecidableRel G.Adj] {α : Type*} {χ : V → α}
    (hSt : IsGraphStable G χ) {x₀ : V} (hx₀ : IsSingleton χ x₀) :
    geom.IsLineSetReadable χ (geom.linesThrough x₀) := by
  have hcard : ∀ w : V, ((geom.linesThrough x₀) ∩ geom.linesThrough w).card =
      if w = x₀ then m else if w ∈ G.neighborFinset x₀ then 1 else 0 := by
    intro w
    by_cases hw : w = x₀
    · subst hw
      simp [geom.card_linesThrough]
    · simp only [hw, ↓reduceIte, G.mem_neighborFinset]
      by_cases hAdj : G.Adj x₀ w
      · simp [hAdj, geom.linesThrough_inter_eq_of_adj hAdj]
      · simp [hAdj, geom.linesThrough_inter_eq_empty_of_not_adj (Ne.symm hw) hAdj]
  have hVisN : IsVisible χ (G.neighborFinset x₀) :=
    isVisible_neighborFinset_of_isSingleton hSt hx₀
  intro u v huv
  rw [hcard u, hcard v]
  by_cases hu : u = x₀
  · subst hu
    have hv : v = u := (hx₀ v (huv.symm))
    simp [hv]
  · have hv : v ≠ x₀ := fun h => hu (hx₀ u (huv.trans (h ▸ rfl)))
    simp only [hu, hv, ↓reduceIte]
    by_cases huN : u ∈ G.neighborFinset x₀
    · have hvN : v ∈ G.neighborFinset x₀ := (hVisN u v huv).1 huN
      simp [huN, hvN]
    · have hvN : v ∉ G.neighborFinset x₀ := fun h => huN ((hVisN u v huv).2 h)
      simp [huN, hvN]

lemma isLineSetVisible_lines [DecidableRel G.Adj] {α : Type*} {χ : V → α}
    (hSt : IsGraphStable G χ) :
    geom.IsLineSetVisible χ geom.lines := by
  refine ⟨fun u v _ => ?_, fun x₀ hx₀ => ?_⟩
  · have hu : geom.lines ∩ geom.linesThrough u = geom.linesThrough u :=
      Finset.inter_eq_right.2 (Finset.filter_subset _ _)
    have hv : geom.lines ∩ geom.linesThrough v = geom.linesThrough v :=
      Finset.inter_eq_right.2 (Finset.filter_subset _ _)
    rw [hu, hv, geom.card_linesThrough u, geom.card_linesThrough v]
  · have hEq : geom.lines ∩ geom.linesThrough x₀ = geom.linesThrough x₀ :=
      Finset.inter_eq_right.2 (Finset.filter_subset _ _)
    rw [hEq]
    exact geom.isLineSetReadable_linesThrough_of_isSingleton hSt hx₀

/-- Key non-uniform observation lemma (generalizing Novotný `arXiv:2612.29404`, Lemma 4.3 to
arbitrary unequal line sizes `[t_min, t_max]` using the fixed threshold `t_min - 2`): if `x₀` is a
singleton and `F` is a visible set of at most `m` vertices not containing `x₀`, then the set of
lines through `x₀` meeting `F` is readable. -/
lemma isLineSetReadable_linesThrough_meeting [DecidableRel G.Adj] {α : Type*} {χ : V → α}
    (ht : 2 * m ^ 2 + 3 ≤ t_min)
    (hSt : IsGraphStable G χ) {x₀ : V} (hx₀ : IsSingleton χ x₀)
    {F : Finset V} (hF_vis : IsVisible χ F) (hx₀F : x₀ ∉ F) (hF_card : F.card ≤ m) :
    geom.IsLineSetReadable χ ((geom.linesThrough x₀).filter (fun ℓ => (ℓ ∩ F).Nonempty)) := by
  classical
  let T := (geom.linesThrough x₀).filter (fun ℓ => (ℓ ∩ F).Nonempty)
  let W := G.neighborFinset x₀ ∩ (F ∪ neighborUnion G F)
  have hW_vis : IsVisible χ W :=
    isVisible_inter (isVisible_neighborFinset_of_isSingleton hSt hx₀)
      (isVisible_union hF_vis (isVisible_neighborUnion hSt hF_vis))
  have hHitVis : IsVisible χ (Finset.univ.filter
      (fun v => t_min - 2 ≤ (G.neighborFinset v ∩ W).card)) :=
    isVisible_neighbor_card_ge hSt hW_vis (t_min - 2)
  -- Threshold separation on neighbors `v ∈ N(x₀)`.
  have hSep : ∀ (v : V) (hAdj : G.Adj x₀ v),
      ((geom.lineOfAdj hAdj ∩ F).Nonempty ↔
        t_min - 2 ≤ (G.neighborFinset v ∩ W).card) := by
    intro v hAdj
    let ℓ := geom.lineOfAdj hAdj
    have hℓ : ℓ ∈ geom.lines := geom.lineOfAdj_mem hAdj
    have hx₀ℓ : x₀ ∈ ℓ := geom.left_mem_lineOfAdj hAdj
    have hvℓ : v ∈ ℓ := geom.right_mem_lineOfAdj hAdj
    have hne_xv : x₀ ≠ v := hAdj.ne
    constructor
    · rintro ⟨f, hf⟩
      rcases Finset.mem_inter.1 hf with ⟨hfℓ, hfF⟩
      have hSub : (ℓ.erase x₀).erase v ⊆ G.neighborFinset v ∩ W := by
        intro z hz
        have hzv : z ≠ v := (Finset.mem_erase.1 hz).1
        have hzx₀ : z ≠ x₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1
        have hzℓ : z ∈ ℓ := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2
        have hAdj_vz : G.Adj v z := (geom.adj_iff_mem_line hzv.symm).2 ⟨ℓ, hℓ, hvℓ, hzℓ⟩
        have hAdj_x₀z : G.Adj x₀ z := (geom.adj_iff_mem_line hzx₀.symm).2 ⟨ℓ, hℓ, hx₀ℓ, hzℓ⟩
        have hzF_or : z ∈ F ∪ neighborUnion G F := by
          by_cases hzf : z = f
          · exact Finset.mem_union.2 (Or.inl (hzf ▸ hfF))
          · refine Finset.mem_union.2 (Or.inr ?_)
            rw [neighborUnion, Finset.mem_biUnion]
            have hAdj_fz : G.Adj f z := (geom.adj_iff_mem_line (Ne.symm hzf)).2 ⟨ℓ, hℓ, hfℓ, hzℓ⟩
            exact ⟨f, hfF, (G.mem_neighborFinset f z).2 hAdj_fz⟩
        exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset v z).2 hAdj_vz,
          Finset.mem_inter.2 ⟨(G.mem_neighborFinset x₀ z).2 hAdj_x₀z, hzF_or⟩⟩
      have hCardEr : ((ℓ.erase x₀).erase v).card = ℓ.card - 2 := by
        have hv_er : v ∈ ℓ.erase x₀ := Finset.mem_erase.2 ⟨hne_xv.symm, hvℓ⟩
        rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem hx₀ℓ]
        omega
      have hle1 : t_min - 2 ≤ ((ℓ.erase x₀).erase v).card := by
        have := geom.line_card_ge ℓ hℓ; omega
      exact hle1.trans (Finset.card_le_card hSub)
    · intro hge
      by_contra hDisj
      have hNotMemF : ∀ z ∈ ℓ, z ∉ F := fun z hzℓ hzF =>
        hDisj ⟨z, Finset.mem_inter.2 ⟨hzℓ, hzF⟩⟩
      let C := G.neighborFinset v ∩ W
      have hSubUnion : C ⊆ ((G.neighborFinset x₀ ∩ G.neighborFinset v) \ ℓ) ∪
          (F.biUnion (fun f => G.neighborFinset f ∩ ℓ)) := by
        intro z hz
        rcases Finset.mem_inter.1 hz with ⟨hvz, hzW⟩
        rcases Finset.mem_inter.1 hzW with ⟨hx₀z, hzFN⟩
        by_cases hzℓ : z ∈ ℓ
        · refine Finset.mem_union.2 (Or.inr ?_)
          rcases Finset.mem_union.1 hzFN with hzF | hzNF
          · exact False.elim (hNotMemF z hzℓ hzF)
          · rw [neighborUnion, Finset.mem_biUnion] at hzNF
            rcases hzNF with ⟨f, hfF, hfz⟩
            exact Finset.mem_biUnion.2 ⟨f, hfF, Finset.mem_inter.2 ⟨hfz, hzℓ⟩⟩
        · refine Finset.mem_union.2 (Or.inl ?_)
          exact Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨hx₀z, hvz⟩, hzℓ⟩
      have hOff := geom.card_off_line_common_neighbors_le hℓ hx₀ℓ hvℓ hne_xv
      have hOn : (F.biUnion (fun f => G.neighborFinset f ∩ ℓ)).card ≤ m ^ 2 := by
        calc
          (F.biUnion (fun f => G.neighborFinset f ∩ ℓ)).card
              ≤ ∑ f ∈ F, (G.neighborFinset f ∩ ℓ).card := Finset.card_biUnion_le
          _ ≤ ∑ _f ∈ F, m := by
            refine Finset.sum_le_sum fun f hfF => ?_
            have hfNot : f ∉ ℓ := fun hfℓ => hNotMemF f hfℓ hfF
            exact geom.card_neighbors_on_line_le hℓ hfNot
          _ = F.card * m := by simp
          _ ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right m hF_card
      have hCub : C.card ≤ (m - 1) ^ 2 + m ^ 2 := by
        calc
          C.card ≤ (((G.neighborFinset x₀ ∩ G.neighborFinset v) \ ℓ) ∪
              (F.biUnion (fun f => G.neighborFinset f ∩ ℓ))).card := Finset.card_le_card hSubUnion
          _ ≤ ((G.neighborFinset x₀ ∩ G.neighborFinset v) \ ℓ).card +
              (F.biUnion (fun f => G.neighborFinset f ∩ ℓ)).card := Finset.card_union_le _ _
          _ ≤ (m - 1) ^ 2 + m ^ 2 := Nat.add_le_add hOff hOn
      have hlt : (m - 1) ^ 2 + m ^ 2 < t_min - 2 := by
        by_cases hm0 : m = 0
        · subst hm0; simp at ht ⊢; omega
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
          have hsq : (m - 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (Nat.sub_le m 1) 2
          omega
      exact not_lt_of_ge hge (lt_of_le_of_lt hCub hlt)
  -- Express `|T ∩ ℒ(w)|` purely in terms of visible sets `{x₀}`, `N(x₀)`, and `hHitVis`.
  have hCardFormula : ∀ w : V,
      (T ∩ geom.linesThrough w).card =
        if w = x₀ then T.card
        else if hN : w ∈ G.neighborFinset x₀ then
          (if t_min - 2 ≤ (G.neighborFinset w ∩ W).card then 1 else 0)
        else 0 := by
    intro w
    by_cases hw : w = x₀
    · subst hw
      simp only [↓reduceIte]
      have hSubT : T ⊆ geom.linesThrough w := Finset.filter_subset _ _
      rw [Finset.inter_eq_left.2 hSubT]
    · simp only [hw, ↓reduceIte]
      by_cases hwN : w ∈ G.neighborFinset x₀
      · simp only [hwN, ↓reduceDIte]
        have hAdj : G.Adj x₀ w := (G.mem_neighborFinset x₀ w).1 hwN
        have hInter : T ∩ geom.linesThrough w =
            ({geom.lineOfAdj hAdj} : Finset (Finset V)).filter (fun ℓ => (ℓ ∩ F).Nonempty) := by
          ext ℓ
          simp only [T, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hℓx₀, hneF⟩, hℓw⟩
            have hmem : ℓ ∈ geom.linesThrough x₀ ∩ geom.linesThrough w :=
              Finset.mem_inter.2 ⟨hℓx₀, hℓw⟩
            rw [geom.linesThrough_inter_eq_of_adj hAdj, Finset.mem_singleton] at hmem
            exact ⟨hmem, hneF⟩
          · rintro ⟨rfl, hneF⟩
            exact ⟨⟨(geom.mem_linesThrough_iff).2 ⟨geom.lineOfAdj_mem hAdj, geom.left_mem_lineOfAdj hAdj⟩,
              hneF⟩,
              (geom.mem_linesThrough_iff).2 ⟨geom.lineOfAdj_mem hAdj, geom.right_mem_lineOfAdj hAdj⟩⟩
        rw [hInter]
        by_cases hMeet : (geom.lineOfAdj hAdj ∩ F).Nonempty
        · have hGe : t_min - 2 ≤ (G.neighborFinset w ∩ W).card := (hSep w hAdj).1 hMeet
          have hFilt : ({geom.lineOfAdj hAdj} : Finset (Finset V)).filter
              (fun ℓ => (ℓ ∩ F).Nonempty) = {geom.lineOfAdj hAdj} := by
            ext ℓ
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ hMeet⟩⟩
          simp [hFilt, hGe]
        · have hNotGe : ¬ (t_min - 2 ≤ (G.neighborFinset w ∩ W).card) :=
            fun h => hMeet ((hSep w hAdj).2 h)
          have hFilt : ({geom.lineOfAdj hAdj} : Finset (Finset V)).filter
              (fun ℓ => (ℓ ∩ F).Nonempty) = ∅ := by
            refine Finset.eq_empty_of_forall_notMem fun ℓ hmem => ?_
            rcases Finset.mem_filter.1 hmem with ⟨hEqL, hneF⟩
            rw [Finset.mem_singleton.1 hEqL] at hneF
            exact hMeet hneF
          simp [hFilt, hNotGe]
      · simp only [hwN, ↓reduceDIte]
        have hNotAdj : ¬ G.Adj x₀ w := fun h => hwN ((G.mem_neighborFinset x₀ w).2 h)
        have hEmpty : T ∩ geom.linesThrough w = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun ℓ hℓ => ?_
          have hsub : T ∩ geom.linesThrough w ⊆ geom.linesThrough x₀ ∩ geom.linesThrough w :=
            Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.Subset.refl _)
          have hmem := hsub hℓ
          rw [geom.linesThrough_inter_eq_empty_of_not_adj (Ne.symm hw) hNotAdj] at hmem
          exact Finset.notMem_empty ℓ hmem
        simp [hEmpty]
  have hVisNx₀ : IsVisible χ (G.neighborFinset x₀) :=
    isVisible_neighborFinset_of_isSingleton hSt hx₀
  intro u v huv
  rw [hCardFormula u, hCardFormula v]
  by_cases hu : u = x₀
  · subst hu
    have hv : v = u := hx₀ v huv.symm
    simp [hv]
  · have hv : v ≠ x₀ := fun h => hu (hx₀ u (huv.trans (h ▸ rfl)))
    simp only [hu, hv, ↓reduceIte]
    by_cases huN : u ∈ G.neighborFinset x₀
    · have hvN : v ∈ G.neighborFinset x₀ := (hVisNx₀ u v huv).1 huN
      simp only [huN, hvN, ↓reduceDIte]
      have hHitEq : u ∈ Finset.univ.filter (fun z => t_min - 2 ≤ (G.neighborFinset z ∩ W).card) ↔
          v ∈ Finset.univ.filter (fun z => t_min - 2 ≤ (G.neighborFinset z ∩ W).card) :=
        hHitVis u v huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hHitEq
      by_cases hGe : t_min - 2 ≤ (G.neighborFinset u ∩ W).card
      · simp [hGe, hHitEq.1 hGe]
      · have hNotGeV : ¬ (t_min - 2 ≤ (G.neighborFinset v ∩ W).card) :=
          fun h => hGe (hHitEq.2 h)
        simp [hGe, hNotGeV]
    · have hvN : v ∉ G.neighborFinset x₀ := fun h => huN ((hVisNx₀ u v huv).2 h)
      simp [huN, hvN]

/-- The line passing through two adjacent singleton vertices is visible. -/
lemma isVisible_lineOfAdj_of_isSingleton [DecidableRel G.Adj] {α : Type*} {χ : V → α}
    (hm : 1 ≤ m) (ht : 2 * m ^ 2 + 3 ≤ t_min)
    (hSt : IsGraphStable G χ) {x₀ x₁ : V}
    (hx₀ : IsSingleton χ x₀) (hx₁ : IsSingleton χ x₁) (hAdj : G.Adj x₀ x₁) :
    IsVisible χ (geom.lineOfAdj hAdj) := by
  have hF_vis : IsVisible χ ({x₁} : Finset V) := isVisible_singleton_of_isSingleton hx₁
  have hx₀F : x₀ ∉ ({x₁} : Finset V) := by simp [hAdj.ne]
  have hF_card : ({x₁} : Finset V).card ≤ m := by simp [hm]
  have hRead := geom.isLineSetReadable_linesThrough_meeting ht hSt hx₀ hF_vis hx₀F hF_card
  have hEq : (geom.linesThrough x₀).filter (fun ℓ => (ℓ ∩ ({x₁} : Finset V)).Nonempty) =
      {geom.lineOfAdj hAdj} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hℓx₀, ⟨z, hz⟩⟩
      rcases Finset.mem_inter.1 hz with ⟨hzℓ, hzx₁⟩
      rw [Finset.mem_singleton.1 hzx₁] at hzℓ
      have hℓx₁ : ℓ ∈ geom.linesThrough x₁ :=
        (geom.mem_linesThrough_iff).2 ⟨((geom.mem_linesThrough_iff).1 hℓx₀).1, hzℓ⟩
      have hmem : ℓ ∈ geom.linesThrough x₀ ∩ geom.linesThrough x₁ :=
        Finset.mem_inter.2 ⟨hℓx₀, hℓx₁⟩
      rwa [geom.linesThrough_inter_eq_of_adj hAdj, Finset.mem_singleton] at hmem
    · rintro rfl
      exact ⟨(geom.mem_linesThrough_iff).2 ⟨geom.lineOfAdj_mem hAdj, geom.left_mem_lineOfAdj hAdj⟩,
        ⟨x₁, Finset.mem_inter.2 ⟨geom.right_mem_lineOfAdj hAdj, Finset.mem_singleton_self x₁⟩⟩⟩
  rw [hEq] at hRead
  exact (geom.isLineSetReadable_singleton_iff (geom.lineOfAdj_mem hAdj)).1 hRead

/-- Restricting a visible line set `T` to `ℒ(x₀)` for a singleton `x₀` yields a visible line set. -/
lemma isLineSetVisible_restrict [DecidableRel G.Adj] {α : Type*} {χ : V → α}
    (hm : 1 ≤ m) (ht : 2 * m ^ 2 + 3 ≤ t_min)
    (hSt : IsGraphStable G χ) {T : Finset (Finset V)} (hT : geom.IsLineSetVisible χ T)
    {x₀ : V} (hx₀ : IsSingleton χ x₀) :
    geom.IsLineSetVisible χ (T ∩ geom.linesThrough x₀) := by
  refine ⟨hT.2 x₀ hx₀, fun x₁ hx₁ => ?_⟩
  by_cases hEqX : x₁ = x₀
  · subst hEqX
    have : T ∩ geom.linesThrough x₁ ∩ geom.linesThrough x₁ = T ∩ geom.linesThrough x₁ := by
      rw [Finset.inter_assoc, Finset.inter_self]
    rw [this]
    exact hT.2 x₁ hx₁
  · by_cases hAdj : G.Adj x₀ x₁
    · have hInter : geom.linesThrough x₀ ∩ geom.linesThrough x₁ = {geom.lineOfAdj hAdj} :=
        geom.linesThrough_inter_eq_of_adj hAdj
      have hAssoc : T ∩ geom.linesThrough x₀ ∩ geom.linesThrough x₁ =
          T ∩ {geom.lineOfAdj hAdj} := by
        rw [Finset.inter_assoc, hInter]
      rw [hAssoc]
      by_cases hIn : geom.lineOfAdj hAdj ∈ T
      · have : T ∩ {geom.lineOfAdj hAdj} = {geom.lineOfAdj hAdj} :=
          Finset.inter_singleton_of_mem hIn
        rw [this]
        exact (geom.isLineSetReadable_singleton_iff (geom.lineOfAdj_mem hAdj)).2
          (geom.isVisible_lineOfAdj_of_isSingleton hm ht hSt hx₀ hx₁ hAdj)
      · have : T ∩ {geom.lineOfAdj hAdj} = ∅ := Finset.inter_singleton_of_notMem hIn
        rw [this]
        exact geom.isLineSetReadable_empty χ
    · have hInter : geom.linesThrough x₀ ∩ geom.linesThrough x₁ = ∅ :=
        geom.linesThrough_inter_eq_empty_of_not_adj (Ne.symm hEqX) hAdj
      have hAssoc : T ∩ geom.linesThrough x₀ ∩ geom.linesThrough x₁ = ∅ := by
        rw [Finset.inter_assoc, hInter, Finset.inter_empty]
      rw [hAssoc]
      exact geom.isLineSetReadable_empty χ

/-- Transfer relation `Γ_{ℓ₀}` on lines: two lines other than `ℓ₀` are related if they belong to
`geom.lines` and meet `ℓ₀` in the same vertex. -/
def lineGamma (ℓ₀ ℓ : Finset V) : Finset (Finset V) :=
  ℓ₀.biUnion (fun v =>
    if ℓ ∈ (geom.linesThrough v).erase ℓ₀ then (geom.linesThrough v).erase ℓ₀ else ∅)

lemma mem_lineGamma_iff {ℓ₀ : Finset V} {ℓ₁ ℓ₂ : Finset V} :
    ℓ₂ ∈ geom.lineGamma ℓ₀ ℓ₁ ↔
      ∃ v ∈ ℓ₀, ℓ₁ ∈ (geom.linesThrough v).erase ℓ₀ ∧ ℓ₂ ∈ (geom.linesThrough v).erase ℓ₀ := by
  unfold lineGamma
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hmem⟩
    by_cases h₁ : ℓ₁ ∈ (geom.linesThrough v).erase ℓ₀
    · simp only [h₁, ↓reduceIte] at hmem
      exact ⟨v, hv, h₁, hmem⟩
    · simp only [h₁, ↓reduceIte, Finset.notMem_empty] at hmem
  · rintro ⟨v, hv, h₁, h₂⟩
    refine ⟨v, hv, ?_⟩
    simp only [h₁, ↓reduceIte, h₂]

lemma lineGamma_symm (ℓ₀ ℓ₁ ℓ₂ : Finset V) :
    ℓ₂ ∈ geom.lineGamma ℓ₀ ℓ₁ ↔ ℓ₁ ∈ geom.lineGamma ℓ₀ ℓ₂ := by
  simp only [mem_lineGamma_iff]
  tauto

lemma lineGamma_self (ℓ₀ ℓ : Finset V) (hne : (geom.lineGamma ℓ₀ ℓ).Nonempty) :
    ℓ ∈ geom.lineGamma ℓ₀ ℓ := by
  rcases hne with ⟨ℓ', hℓ'⟩
  rcases geom.mem_lineGamma_iff.1 hℓ' with ⟨v, hv, h₁, _⟩
  exact geom.mem_lineGamma_iff.2 ⟨v, hv, h₁, h₁⟩

lemma lineGamma_eq_of_mem {ℓ₀ ℓ : Finset V} (hℓ₀ : ℓ₀ ∈ geom.lines)
    {v : V} (hv : v ∈ ℓ₀) (hℓ : ℓ ∈ (geom.linesThrough v).erase ℓ₀) :
    geom.lineGamma ℓ₀ ℓ = (geom.linesThrough v).erase ℓ₀ := by
  ext ℓ'
  rw [geom.mem_lineGamma_iff]
  constructor
  · rintro ⟨w, hw, hℓw, hℓ'w⟩
    have hvw : w = v := by
      by_contra hne
      have hneL : ℓ ≠ ℓ₀ := (Finset.mem_erase.1 hℓ).1
      have hℓ_mem : ℓ ∈ geom.lines := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ).2).1
      have hvℓ : v ∈ ℓ := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ).2).2
      have hwℓ : w ∈ ℓ := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓw).2).2
      exact hneL (geom.eq_of_mem_of_mem hℓ_mem hℓ₀ hne hwℓ hvℓ hw hv)
    rwa [hvw] at hℓ'w
  · intro hℓ'
    exact ⟨v, hv, hℓ, hℓ'⟩

lemma card_lineGamma_le {ℓ₀ : Finset V} (hℓ₀ : ℓ₀ ∈ geom.lines) (ℓ : Finset V) :
    (geom.lineGamma ℓ₀ ℓ).card ≤ m - 1 := by
  by_cases hne : (geom.lineGamma ℓ₀ ℓ).Nonempty
  · rcases hne with ⟨ℓ', hℓ'⟩
    rcases geom.mem_lineGamma_iff.1 hℓ' with ⟨v, hv, h₁, _⟩
    rw [geom.lineGamma_eq_of_mem hℓ₀ hv h₁,
      Finset.card_erase_of_mem ((geom.mem_linesThrough_iff).2 ⟨hℓ₀, hv⟩), geom.card_linesThrough v]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Spreading a visible line set `T` along `Γ_{ℓ₀}` for a visible line `ℓ₀` yields a visible line
set. -/
lemma isLineSetVisible_spread [DecidableRel G.Adj] {α : Type*} {χ : V → α}
    (ht : 2 * m ^ 2 + 3 ≤ t_min)
    (hSt : IsGraphStable G χ) {T : Finset (Finset V)} (hT : geom.IsLineSetVisible χ T)
    {ℓ₀ : Finset V} (hℓ₀ : ℓ₀ ∈ geom.lines) (hℓ₀_vis : IsVisible χ ℓ₀) :
    geom.IsLineSetVisible χ (relImage (geom.lineGamma ℓ₀) T) := by
  classical
  let F : Finset V := ℓ₀.filter (fun v => (T.erase ℓ₀ ∩ geom.linesThrough v).Nonempty)
  -- Show `F` is visible in `χ`.
  have hF_vis : IsVisible χ F := by
    intro u v huv
    simp only [F, Finset.mem_filter]
    have huℓ₀_iff : u ∈ ℓ₀ ↔ v ∈ ℓ₀ := hℓ₀_vis u v huv
    constructor
    · rintro ⟨huℓ₀, hneU⟩
      have hvℓ₀ : v ∈ ℓ₀ := huℓ₀_iff.1 huℓ₀
      refine ⟨hvℓ₀, ?_⟩
      have hReadEr : geom.IsLineSetReadable χ (T \ (T ∩ {ℓ₀})) := by
        refine geom.isLineSetReadable_sdiff Finset.inter_subset_left hT.1 ?_
        by_cases hIn : ℓ₀ ∈ T
        · rw [Finset.inter_singleton_of_mem hIn]
          exact (geom.isLineSetReadable_singleton_iff hℓ₀).2 hℓ₀_vis
        · rw [Finset.inter_singleton_of_notMem hIn]
          exact geom.isLineSetReadable_empty χ
      have hEraseEq : T.erase ℓ₀ = T \ (T ∩ {ℓ₀}) := by
        ext ℓ'; simp; tauto
      rw [← hEraseEq] at hReadEr
      rw [← Finset.card_pos, ← hReadEr u v huv, Finset.card_pos]
      exact hneU
    · rintro ⟨hvℓ₀, hneV⟩
      have huℓ₀ : u ∈ ℓ₀ := huℓ₀_iff.2 hvℓ₀
      refine ⟨huℓ₀, ?_⟩
      have hReadEr : geom.IsLineSetReadable χ (T \ (T ∩ {ℓ₀})) := by
        refine geom.isLineSetReadable_sdiff Finset.inter_subset_left hT.1 ?_
        by_cases hIn : ℓ₀ ∈ T
        · rw [Finset.inter_singleton_of_mem hIn]
          exact (geom.isLineSetReadable_singleton_iff hℓ₀).2 hℓ₀_vis
        · rw [Finset.inter_singleton_of_notMem hIn]
          exact geom.isLineSetReadable_empty χ
      have hEraseEq : T.erase ℓ₀ = T \ (T ∩ {ℓ₀}) := by
        ext ℓ'; simp; tauto
      rw [← hEraseEq] at hReadEr
      rw [← Finset.card_pos, hReadEr u v huv, Finset.card_pos]
      exact hneV
  -- Identify `relImage (lineGamma ℓ₀) T` with `F.biUnion (fun z => (linesThrough z).erase ℓ₀)`.
  have hGammaEq : relImage (geom.lineGamma ℓ₀) T =
      F.biUnion (fun z => (geom.linesThrough z).erase ℓ₀) := by
    ext ℓ'
    simp only [relImage, Finset.mem_biUnion, geom.mem_lineGamma_iff, F, Finset.mem_filter]
    constructor
    · rintro ⟨ℓ₁, hℓ₁T, z, hzℓ₀, hℓ₁z, hℓ'z⟩
      have hne10 : ℓ₁ ≠ ℓ₀ := (Finset.mem_erase.1 hℓ₁z).1
      have hmem1 : ℓ₁ ∈ T.erase ℓ₀ ∩ geom.linesThrough z :=
        Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨hne10, hℓ₁T⟩, (Finset.mem_erase.1 hℓ₁z).2⟩
      exact ⟨z, ⟨hzℓ₀, ⟨ℓ₁, hmem1⟩⟩, hℓ'z⟩
    · rintro ⟨z, ⟨hzℓ₀, ⟨ℓ₁, hmem1⟩⟩, hℓ'z⟩
      rcases Finset.mem_inter.1 hmem1 with ⟨hℓ₁Er, hℓ₁z⟩
      rcases Finset.mem_erase.1 hℓ₁Er with ⟨hne10, hℓ₁T⟩
      exact ⟨ℓ₁, hℓ₁T, z, hzℓ₀, Finset.mem_erase.2 ⟨hne10, hℓ₁z⟩, hℓ'z⟩
  let GT := relImage (geom.lineGamma ℓ₀) T
  -- Readability of `GT`: compute `(GT ∩ linesThrough w).card` for `w ∈ ℓ₀` vs `w ∉ ℓ₀`.
  have hGT_card : ∀ w : V,
      (GT ∩ geom.linesThrough w).card =
        if w ∈ ℓ₀ then (if w ∈ F then m - 1 else 0)
        else (G.neighborFinset w ∩ F).card := by
    intro w
    by_cases hwℓ₀ : w ∈ ℓ₀
    · simp only [hwℓ₀, ↓reduceIte]
      by_cases hwF : w ∈ F
      · simp only [hwF, ↓reduceIte]
        have hInter : GT ∩ geom.linesThrough w = (geom.linesThrough w).erase ℓ₀ := by
          ext ℓ'
          simp only [GT, hGammaEq, Finset.mem_inter, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨z, _, hℓ'z⟩, hℓ'w⟩
            exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hℓ'z).1, hℓ'w⟩
          · intro hℓ'w
            exact ⟨⟨w, hwF, hℓ'w⟩, (Finset.mem_erase.1 hℓ'w).2⟩
        rw [hInter, Finset.card_erase_of_mem ((geom.mem_linesThrough_iff).2 ⟨hℓ₀, hwℓ₀⟩),
          geom.card_linesThrough w]
      · simp only [hwF, ↓reduceIte]
        have hInter : GT ∩ geom.linesThrough w = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun ℓ' hmem => ?_
          rw [Finset.mem_inter, show GT = _ from hGammaEq, Finset.mem_biUnion] at hmem
          rcases hmem with ⟨⟨z, hzF, hℓ'z⟩, hℓ'w⟩
          have hzw : z = w := by
            by_contra hne
            have hneL : ℓ' ≠ ℓ₀ := (Finset.mem_erase.1 hℓ'z).1
            have hℓ' : ℓ' ∈ geom.lines := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'z).2).1
            have hzℓ' : z ∈ ℓ' := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'z).2).2
            have hwℓ' : w ∈ ℓ' := ((geom.mem_linesThrough_iff).1 hℓ'w).2
            have hzℓ₀ : z ∈ ℓ₀ := (Finset.mem_filter.1 hzF).1
            exact hneL (geom.eq_of_mem_of_mem hℓ' hℓ₀ hne hzℓ' hwℓ' hzℓ₀ hwℓ₀)
          exact hwF (hzw ▸ hzF)
        simp [hInter]
    · simp only [hwℓ₀, ↓reduceIte]
      -- Bijection between `G.neighborFinset w ∩ F` and `GT ∩ geom.linesThrough w`.
      let ψ : V → Finset V := fun z => if h : G.Adj w z then geom.lineOfAdj h else ∅
      have hbij : Finset.card (G.neighborFinset w ∩ F) = Finset.card (GT ∩ geom.linesThrough w) := by
        refine Finset.card_bij (fun z _ => ψ z) ?_ ?_ ?_
        · intro z hz
          rcases Finset.mem_inter.1 hz with ⟨hwzN, hzF⟩
          have hwz : G.Adj w z := (G.mem_neighborFinset w z).1 hwzN
          dsimp [ψ]
          simp only [hwz, ↓reduceDIte, Finset.mem_inter, show GT = _ from hGammaEq,
            Finset.mem_biUnion]
          have hneL : geom.lineOfAdj hwz ≠ ℓ₀ := fun hEq =>
            hwℓ₀ (hEq ▸ geom.left_mem_lineOfAdj hwz)
          refine ⟨⟨z, hzF, Finset.mem_erase.2
            ⟨hneL, (geom.mem_linesThrough_iff).2 ⟨geom.lineOfAdj_mem hwz, geom.right_mem_lineOfAdj hwz⟩⟩⟩,
            (geom.mem_linesThrough_iff).2 ⟨geom.lineOfAdj_mem hwz, geom.left_mem_lineOfAdj hwz⟩⟩
        · intro z₁ hz₁ z₂ hz₂ hEq
          have hwz₁ : G.Adj w z₁ := (G.mem_neighborFinset w z₁).1 (Finset.mem_inter.1 hz₁).1
          have hwz₂ : G.Adj w z₂ := (G.mem_neighborFinset w z₂).1 (Finset.mem_inter.1 hz₂).1
          have hz₁ℓ₀ : z₁ ∈ ℓ₀ := (Finset.mem_filter.1 (Finset.mem_inter.1 hz₁).2).1
          have hz₂ℓ₀ : z₂ ∈ ℓ₀ := (Finset.mem_filter.1 (Finset.mem_inter.1 hz₂).2).1
          dsimp [ψ] at hEq
          simp only [hwz₁, hwz₂, ↓reduceDIte] at hEq
          by_contra hne
          have hneL : geom.lineOfAdj hwz₁ ≠ ℓ₀ := fun hL =>
            hwℓ₀ (hL ▸ geom.left_mem_lineOfAdj hwz₁)
          have hz₂_in₁ : z₂ ∈ geom.lineOfAdj hwz₁ := by
            rw [hEq]; exact geom.right_mem_lineOfAdj hwz₂
          exact hneL (geom.eq_of_mem_of_mem (geom.lineOfAdj_mem hwz₁) hℓ₀ hne
            (geom.right_mem_lineOfAdj hwz₁) hz₂_in₁ hz₁ℓ₀ hz₂ℓ₀)
        · intro ℓ' hℓ'
          rw [Finset.mem_inter, show GT = _ from hGammaEq, Finset.mem_biUnion] at hℓ'
          rcases hℓ' with ⟨⟨z, hzF, hℓ'z⟩, hℓ'w⟩
          have hℓ'_mem : ℓ' ∈ geom.lines := ((geom.mem_linesThrough_iff).1 hℓ'w).1
          have hwℓ' : w ∈ ℓ' := ((geom.mem_linesThrough_iff).1 hℓ'w).2
          have hzℓ' : z ∈ ℓ' := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'z).2).2
          have hzℓ₀ : z ∈ ℓ₀ := (Finset.mem_filter.1 hzF).1
          have hwz_ne : w ≠ z := fun h => hwℓ₀ (h ▸ hzℓ₀)
          have hwz : G.Adj w z := (geom.adj_iff_mem_line hwz_ne).2 ⟨ℓ', hℓ'_mem, hwℓ', hzℓ'⟩
          refine ⟨z, Finset.mem_inter.2 ⟨(G.mem_neighborFinset w z).2 hwz, hzF⟩, ?_⟩
          dsimp [ψ]
          simp only [hwz, ↓reduceDIte]
          exact (geom.lineOfAdj_unique hwz hℓ'_mem hwℓ' hzℓ').symm
      exact hbij.symm
  have hReadGT : geom.IsLineSetReadable χ GT := by
    intro u v huv
    rw [hGT_card u, hGT_card v]
    by_cases huℓ₀ : u ∈ ℓ₀
    · have hvℓ₀ : v ∈ ℓ₀ := (hℓ₀_vis u v huv).1 huℓ₀
      simp only [huℓ₀, hvℓ₀, ↓reduceIte]
      by_cases huF : u ∈ F
      · simp [huF, (hF_vis u v huv).1 huF]
      · have hvF : v ∉ F := fun h => huF ((hF_vis u v huv).2 h)
        simp [huF, hvF]
    · have hvℓ₀ : v ∉ ℓ₀ := fun h => huℓ₀ ((hℓ₀_vis u v huv).2 h)
      simp only [huℓ₀, hvℓ₀, ↓reduceIte]
      exact hSt u v huv F hF_vis
  refine ⟨hReadGT, fun x₀ hx₀ => ?_⟩
  by_cases hx₀ℓ₀ : x₀ ∈ ℓ₀
  · by_cases hx₀F : x₀ ∈ F
    · have hEq : GT ∩ geom.linesThrough x₀ = (geom.linesThrough x₀).erase ℓ₀ := by
        ext ℓ'
        simp only [GT, hGammaEq, Finset.mem_inter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨z, _, hℓ'z⟩, hℓ'x₀⟩
          exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hℓ'z).1, hℓ'x₀⟩
        · intro hℓ'x₀
          exact ⟨⟨x₀, hx₀F, hℓ'x₀⟩, (Finset.mem_erase.1 hℓ'x₀).2⟩
      have hEraseEq : (geom.linesThrough x₀).erase ℓ₀ = geom.linesThrough x₀ \ {ℓ₀} := by
        ext ℓ'; simp [and_comm]
      have hSub : ({ℓ₀} : Finset (Finset V)) ⊆ geom.linesThrough x₀ := by
        intro ℓ' hℓ'
        rw [Finset.mem_singleton.1 hℓ']
        exact (geom.mem_linesThrough_iff).2 ⟨hℓ₀, hx₀ℓ₀⟩
      rw [hEq, hEraseEq]
      exact geom.isLineSetReadable_sdiff hSub
        (geom.isLineSetReadable_linesThrough_of_isSingleton hSt hx₀)
        ((geom.isLineSetReadable_singleton_iff hℓ₀).2 hℓ₀_vis)
    · have hEq : GT ∩ geom.linesThrough x₀ = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun ℓ' hmem => ?_
        rw [Finset.mem_inter, show GT = _ from hGammaEq, Finset.mem_biUnion] at hmem
        rcases hmem with ⟨⟨z, hzF, hℓ'z⟩, hℓ'x₀⟩
        have hzx₀ : z = x₀ := by
          by_contra hne
          have hneL : ℓ' ≠ ℓ₀ := (Finset.mem_erase.1 hℓ'z).1
          have hℓ' : ℓ' ∈ geom.lines := ((geom.mem_linesThrough_iff).1 hℓ'x₀).1
          have hzℓ' : z ∈ ℓ' := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'z).2).2
          have hx₀ℓ' : x₀ ∈ ℓ' := ((geom.mem_linesThrough_iff).1 hℓ'x₀).2
          have hzℓ₀ : z ∈ ℓ₀ := (Finset.mem_filter.1 hzF).1
          exact hneL (geom.eq_of_mem_of_mem hℓ' hℓ₀ hne hzℓ' hx₀ℓ' hzℓ₀ hx₀ℓ₀)
        exact hx₀F (hzx₀ ▸ hzF)
      rw [hEq]
      exact geom.isLineSetReadable_empty χ
  · -- `x₀ ∉ ℓ₀`: `GT ∩ ℒ(x₀)` is the set of lines through `x₀` meeting `F' := N(x₀) ∩ F`.
    let F' : Finset V := G.neighborFinset x₀ ∩ F
    have hF'_vis : IsVisible χ F' :=
      isVisible_inter (isVisible_neighborFinset_of_isSingleton hSt hx₀) hF_vis
    have hx₀F' : x₀ ∉ F' := fun h =>
      G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).1 (Finset.mem_inter.1 h).1)
    have hF'_card : F'.card ≤ m := by
      have hSub : F' ⊆ G.neighborFinset x₀ ∩ ℓ₀ :=
        Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.filter_subset _ _)
      exact (Finset.card_le_card hSub).trans (geom.card_neighbors_on_line_le hℓ₀ hx₀ℓ₀)
    have hEq : GT ∩ geom.linesThrough x₀ =
        (geom.linesThrough x₀).filter (fun ℓ => (ℓ ∩ F').Nonempty) := by
      ext ℓ'
      simp only [GT, hGammaEq, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨⟨z, hzF, hℓ'z⟩, hℓ'x₀⟩
        refine ⟨hℓ'x₀, ⟨z, Finset.mem_inter.2 ⟨?_, ?_⟩⟩⟩
        · exact ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'z).2).2
        · have hzℓ₀ : z ∈ ℓ₀ := (Finset.mem_filter.1 hzF).1
          have hzx₀ : x₀ ≠ z := fun h => hx₀ℓ₀ (h ▸ hzℓ₀)
          have hℓ'_mem : ℓ' ∈ geom.lines := ((geom.mem_linesThrough_iff).1 hℓ'x₀).1
          have hx₀ℓ' : x₀ ∈ ℓ' := ((geom.mem_linesThrough_iff).1 hℓ'x₀).2
          have hzℓ' : z ∈ ℓ' := ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'z).2).2
          have hAdj : G.Adj x₀ z := (geom.adj_iff_mem_line hzx₀).2 ⟨ℓ', hℓ'_mem, hx₀ℓ', hzℓ'⟩
          exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset x₀ z).2 hAdj, hzF⟩
      · rintro ⟨hℓ'x₀, ⟨z, hz⟩⟩
        rcases Finset.mem_inter.1 hz with ⟨hzℓ', hzF'⟩
        rcases Finset.mem_inter.1 hzF' with ⟨_, hzF⟩
        have hℓ'_mem : ℓ' ∈ geom.lines := ((geom.mem_linesThrough_iff).1 hℓ'x₀).1
        have hx₀ℓ' : x₀ ∈ ℓ' := ((geom.mem_linesThrough_iff).1 hℓ'x₀).2
        have hneL : ℓ' ≠ ℓ₀ := fun hEqL => hx₀ℓ₀ (hEqL ▸ hx₀ℓ')
        exact ⟨⟨z, hzF, Finset.mem_erase.2 ⟨hneL, (geom.mem_linesThrough_iff).2 ⟨hℓ'_mem, hzℓ'⟩⟩⟩,
          hℓ'x₀⟩
    rw [hEq]
    exact geom.isLineSetReadable_linesThrough_meeting ht hSt hx₀ hF'_vis hx₀F' hF'_card

/-! ### Line Witness-List Weight Lower Bound -/

/-- Every undistinguished pair `(x, y)` of distinct vertices forces line witness-list weight at
least `1` on `geom.lines`. -/
lemma one_le_pairWeight [DecidableRel G.Adj] (hm : 3 ≤ m)
    (pins : List V) {x y : V} (hne : x ≠ y)
    (hundist : wlColor G pins x = wlColor G pins y) :
    1 ≤ pairWeight (fun c T => geom.IsLineSetVisible c (T ∩ geom.lines))
      geom.lines G pins x y := by
  classical
  let VisL : (V → ℕ) → Finset (Finset V) → Prop :=
    fun c T => geom.IsLineSetVisible c (T ∩ geom.lines)
  have hUniv : ∀ p : List V, VisL (wlColor G p) Finset.univ := by
    intro p
    dsimp [VisL]
    rw [Finset.univ_inter]
    exact geom.isLineSetVisible_lines (wlColor_stable G p)
  let Lx := geom.linesThrough x \ geom.linesThrough y
  let Ly := geom.linesThrough y \ geom.linesThrough x
  have hCardEq : Lx.card = Ly.card := by
    have h1 := Finset.card_sdiff_add_card_inter (geom.linesThrough x) (geom.linesThrough y)
    have h2 := Finset.card_sdiff_add_card_inter (geom.linesThrough y) (geom.linesThrough x)
    rw [geom.card_linesThrough x] at h1
    rw [Finset.inter_comm (geom.linesThrough y), geom.card_linesThrough y] at h2
    dsimp [Lx, Ly]
    omega
  have hLx_pos : 1 ≤ Lx.card := by
    have h1 := Finset.card_sdiff_add_card_inter (geom.linesThrough x) (geom.linesThrough y)
    have h2 := geom.card_linesThrough_inter_le_one hne
    rw [geom.card_linesThrough x] at h1
    dsimp [Lx]
    omega
  have hLy_pos : (0 : ℝ) < (Ly.card : ℝ) := by
    rw [← hCardEq]; exact_mod_cast hLx_pos
  have hWL_Lx : ∀ ℓ ∈ Lx, IsWitnessList VisL G pins x y ℓ Ly := by
    intro ℓ hℓ
    have hℓ_not_Ly : ℓ ∉ Ly := fun hmem =>
      (Finset.mem_sdiff.1 hmem).2 (Finset.mem_sdiff.1 hℓ).1
    refine ⟨hℓ_not_Ly, fun more hEq' T hVisT hℓT => ?_⟩
    have hℓ_in_lines : ℓ ∈ geom.lines :=
      ((geom.mem_linesThrough_iff).1 (Finset.mem_sdiff.1 hℓ).1).1
    let T' := T ∩ geom.lines
    have hReadT' : geom.IsLineSetReadable (wlColor G (pins ++ more)) T' := hVisT.1
    have hCardXY : (T' ∩ geom.linesThrough x).card = (T' ∩ geom.linesThrough y).card :=
      hReadT' x y hEq'
    have hSplitX := Finset.card_sdiff_add_card_inter
      (T' ∩ geom.linesThrough x) (geom.linesThrough y)
    have hSplitY := Finset.card_sdiff_add_card_inter
      (T' ∩ geom.linesThrough y) (geom.linesThrough x)
    have hInterComm : (T' ∩ geom.linesThrough x) ∩ geom.linesThrough y =
        (T' ∩ geom.linesThrough y) ∩ geom.linesThrough x := by
      ext ℓ'; simp only [Finset.mem_inter]; tauto
    have hSdiffX : (T' ∩ geom.linesThrough x) \ geom.linesThrough y = T' ∩ Lx := by
      ext ℓ'; simp [Lx, Finset.mem_sdiff, and_assoc]
    have hSdiffY : (T' ∩ geom.linesThrough y) \ geom.linesThrough x = T' ∩ Ly := by
      ext ℓ'; simp [Ly, Finset.mem_sdiff, and_assoc]
    rw [hSdiffX] at hSplitX
    rw [hSdiffY, ← hInterComm] at hSplitY
    have hEqSdiff : (T' ∩ Lx).card = (T' ∩ Ly).card := by omega
    have hℓ_in_Tx : ℓ ∈ T' ∩ Lx :=
      Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hℓT, hℓ_in_lines⟩, hℓ⟩
    have hPosY : 0 < (T' ∩ Ly).card := by
      rw [← hEqSdiff]
      exact Finset.card_pos.2 ⟨ℓ, hℓ_in_Tx⟩
    rcases Finset.card_pos.1 hPosY with ⟨ℓ', hℓ'⟩
    rcases Finset.mem_inter.1 hℓ' with ⟨hℓ'T', hℓ'Ly⟩
    exact ⟨ℓ', Finset.mem_inter.2 ⟨hℓ'Ly, (Finset.mem_inter.1 hℓ'T').1⟩⟩
  have hSubLx : Lx ⊆ geom.lines :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  calc
    (1 : ℝ) = (Lx.card : ℝ) * (1 / (Ly.card : ℝ)) := by
      rw [hCardEq, mul_one_div_cancel (ne_of_gt hLy_pos)]
    _ = ∑ _ℓ ∈ Lx, (1 / (Ly.card : ℝ)) := by simp
    _ ≤ ∑ ℓ ∈ Lx, elemWeight VisL G pins x y ℓ :=
      Finset.sum_le_sum fun ℓ hℓ => le_elemWeight_of_isWitnessList hUniv hundist (hWL_Lx ℓ hℓ)
    _ ≤ ∑ ℓ ∈ geom.lines, elemWeight VisL G pins x y ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubLx
        (fun ℓ _ _ => elemWeight_nonneg VisL G pins x y ℓ)

end PointRegularCliqueGeometry

/-! ## Main Non-Uniform Clique-Geometry Splitting Theorem -/

/-- Explicit step-parameter `B = max(3, 9 |V| / (2 t_min^2))` governing decoupled 3-pin list
progress on a non-uniform `PointRegularCliqueGeometry`. -/
noncomputable def cliqueGeomParam (n t_min : ℕ) : ℝ :=
  max 3 (9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2)))

/-- Explicit upper bound `3 * (⌊64 B^4 ln(2 B n^3)⌋ + 1)` on the number of individualized vertices
needed for naive 1-dimensional color refinement to completely split `V`. -/
noncomputable def cliqueGeomPinBound (n t_min : ℕ) : ℕ :=
  let B := cliqueGeomParam n t_min
  3 * (Nat.floor (64 * B ^ 4 * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1)

/-- Main non-uniform clique-geometry splitting theorem: for any finite simple graph `G` admitting a
`PointRegularCliqueGeometry G m t_min` with `m ≥ 3` and `t_min ≥ 2 m^2 + 3` (with zero upper bound
on `max_{ℓ ∈ lines} |ℓ|`, zero strong-regularity assumption, and zero transitivity assumption),
there exists a tuple `pins` of at most `cliqueGeomPinBound |V| t_min = O((1 + |V|/t_min^2)^4 log |V|)`
vertices such that 1-dimensional naive color refinement `wlColor G pins` is discrete. -/
theorem pointRegularCliqueGeometry_exists_discrete_pins
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m t_min : ℕ}
    (geom : PointRegularCliqueGeometry G m t_min)
    (hm : 3 ≤ m) (ht : 2 * m ^ 2 + 3 ≤ t_min) :
    ∃ pins : List V,
      pins.length ≤ cliqueGeomPinBound (Fintype.card V) t_min ∧
      IsDiscrete (wlColor G pins) := by
  classical
  have ht21 : 21 ≤ t_min := by nlinarith
  have hV : Nonempty V := inferInstance
  have hLinesNe : geom.lines.Nonempty := geom.lines_nonempty hV (by omega)
  have hLposNat : 1 ≤ geom.lines.card := Finset.one_le_card.2 hLinesNe
  have hLltN : geom.lines.card < Fintype.card V := geom.lines_card_lt_card_V hV hm ht
  have h2t2_lt_3n : 2 * t_min ^ 2 < 3 * Fintype.card V := geom.two_tmin_sq_lt_three_card_V hV hm ht
  have hCardV2 : 2 ≤ Fintype.card V := by nlinarith
  let n : ℕ := Fintype.card V
  let L : ℕ := geom.lines.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLposNat
  have ht_pos : (0 : ℝ) < (t_min : ℝ) := by exact_mod_cast (show 0 < t_min by omega)
  let B : ℝ := cliqueGeomParam n t_min
  have hB3 : (3 : ℝ) ≤ B := le_max_left _ _
  have hB2 : (2 : ℝ) ≤ B := by linarith
  have hB_ge_ratio : 9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2)) ≤ B := le_max_right _ _
  let η : ℝ := ((m - 2 : ℕ) : ℝ) / (L : ℝ)
  have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by
    have : 1 ≤ m - 2 := by omega
    exact_mod_cast this
  have hη_pos : 0 < η := div_pos hm2_pos hL_pos
  -- Choose two distinct representative endpoints `(x₀(ℓ₀), x₁(ℓ₀))` on each line `ℓ₀ : geom.lines`.
  have hRepExists : ∀ ℓ₀ : { ℓ : Finset V // ℓ ∈ geom.lines },
      ∃ p : V × V, p.1 ∈ ℓ₀.1 ∧ p.2 ∈ ℓ₀.1 ∧ p.1 ≠ p.2 := by
    intro ℓ₀
    have hcard2 : 1 < ℓ₀.1.card := by
      have := geom.line_card_ge ℓ₀.1 ℓ₀.2; omega
    rcases Finset.one_lt_card.1 hcard2 with ⟨x₀, hx₀, x₁, hx₁, hne⟩
    exact ⟨(x₀, x₁), hx₀, hx₁, hne⟩
  let repPair : { ℓ : Finset V // ℓ ∈ geom.lines } → V × V :=
    fun ℓ₀ => Classical.choose (hRepExists ℓ₀)
  have hRepSpec : ∀ ℓ₀ : { ℓ : Finset V // ℓ ∈ geom.lines },
      (repPair ℓ₀).1 ∈ ℓ₀.1 ∧ (repPair ℓ₀).2 ∈ ℓ₀.1 ∧ (repPair ℓ₀).1 ≠ (repPair ℓ₀).2 :=
    fun ℓ₀ => Classical.choose_spec (hRepExists ℓ₀)
  -- Product uniform probability distribution on `Ω = V × geom.lines`.
  let Ω := V × { ℓ : Finset V // ℓ ∈ geom.lines }
  have hCardΩ : Fintype.card Ω = n * L := by
    dsimp [Ω, n, L]
    rw [Fintype.card_prod, Fintype.card_coe]
  have hΩ_pos : (0 : ℝ) < (n : ℝ) * (L : ℝ) := mul_pos hn_pos hL_pos
  let μ : FinProb Ω := {
    prob := fun _ => 1 / ((n : ℝ) * (L : ℝ))
    prob_nonneg := fun _ => by positivity
    sum_prob := by
      rw [Finset.sum_const, Finset.card_univ, hCardΩ, nsmul_eq_mul, Nat.cast_mul]
      exact mul_one_div_cancel (ne_of_gt hΩ_pos)
  }
  have hExpectFst : ∀ f : V → ℝ,
      μ.expect (fun ω : Ω => f ω.1) = (∑ y₀ : V, f y₀) / (n : ℝ) := by
    intro f
    dsimp [FinProb.expect, μ, Ω]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hInner : ∀ y₀ : V,
        ∑ _ℓ₀ : { ℓ : Finset V // ℓ ∈ geom.lines }, f y₀ = (L : ℝ) * f y₀ := by
      intro y₀
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    simp_rw [hInner, ← Finset.mul_sum]
    field_simp [ne_of_gt hn_pos, ne_of_gt hL_pos]
  have hExpectSnd : ∀ g : Finset V → ℝ,
      μ.expect (fun ω : Ω => g ω.2.1) = (∑ ℓ₀ ∈ geom.lines, g ℓ₀) / (L : ℝ) := by
    intro g
    dsimp [FinProb.expect, μ, Ω]
    rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
    have hInner : ∀ ℓ₀ : { ℓ : Finset V // ℓ ∈ geom.lines },
        ∑ _y₀ : V, g ℓ₀.1 = (n : ℝ) * g ℓ₀.1 := by
      intro ℓ₀
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hInner, ← Finset.mul_sum, Finset.univ_eq_attach, Finset.sum_attach geom.lines g]
    field_simp [ne_of_gt hn_pos, ne_of_gt hL_pos]
  -- Define `Vis`, `stepPins`, `ρ`, `Γ`, `D = m - 1`.
  let VisL : (V → ℕ) → Finset (Finset V) → Prop :=
    fun c T => geom.IsLineSetVisible c (T ∩ geom.lines)
  let stepPins : Ω → List V := fun ω => [ω.1, (repPair ω.2).1, (repPair ω.2).2]
  let ρ : Ω → Finset V → ℝ := fun ω ℓ =>
    if ℓ ∈ geom.lines ∧ ω.1 ∈ ℓ then (n : ℝ) / (t_min : ℝ) else 0
  let Γ : Ω → Finset V → Finset (Finset V) := fun ω ℓ => geom.lineGamma ω.2.1 ℓ
  let D : ℕ := m - 1
  -- Verify `ObeysListRules`.
  have hRules : ObeysListRules VisL G stepPins ρ Γ D := by
    refine {
      D_pos := by omega
      vis_univ := fun p => by
        dsimp [VisL]
        rw [Finset.univ_inter]
        exact geom.isLineSetVisible_lines (wlColor_stable G p)
      rho_nonneg := fun ω ℓ => by
        dsimp [ρ]
        split_ifs
        · positivity
        · exact le_rfl
      gamma_symm := fun ω ℓ₁ ℓ₂ => geom.lineGamma_symm ω.2.1 ℓ₁ ℓ₂
      gamma_self := fun ω ℓ hne => geom.lineGamma_self ω.2.1 ℓ hne
      gamma_card_le := fun ω ℓ => geom.card_lineGamma_le ω.2.2 ℓ
      restriction := ?_
      transfer := ?_
    }
    · intro ω pins x y ℓ S hne hundist' hWL hρ_pos
      dsimp [ρ] at hρ_pos
      have hℓ_cond : ℓ ∈ geom.lines ∧ ω.1 ∈ ℓ := by
        by_contra hnc
        simp [hnc] at hρ_pos
      have hFilterEq : S.filter (fun ℓ' => ρ ω ℓ' = ρ ω ℓ) = S ∩ geom.linesThrough ω.1 := by
        ext ℓ'
        simp only [Finset.mem_filter, Finset.mem_inter, PointRegularCliqueGeometry.mem_linesThrough_iff, ρ]
        have hpos_val : (0 : ℝ) < (n : ℝ) / (t_min : ℝ) := div_pos hn_pos ht_pos
        simp only [hℓ_cond, and_self, ↓reduceIte]
        constructor
        · rintro ⟨hS, hEqR⟩
          refine ⟨hS, ?_⟩
          by_contra hnc
          simp [hnc, ne_of_lt hpos_val] at hEqR
        · rintro ⟨hS, hmem⟩
          exact ⟨hS, by simp [hmem]⟩
      rw [hFilterEq]
      refine ⟨fun hmem => hWL.1 (Finset.mem_inter.1 hmem).1, fun more hEq'' T hVisT hℓT => ?_⟩
      let pins' := (pins ++ stepPins ω) ++ more
      have hy₀_mem : ω.1 ∈ pins' := by
        dsimp [pins', stepPins]
        simp
      have hy₀_sing : IsSingleton (wlColor G pins') ω.1 :=
        wlColor_isSingleton_of_mem G hy₀_mem
      have hSt' : IsGraphStable G (wlColor G pins') := wlColor_stable G pins'
      have hVisRestr : VisL (wlColor G (pins ++ (stepPins ω ++ more)))
          (T ∩ geom.linesThrough ω.1) := by
        dsimp [VisL]
        have hInterEq : (T ∩ geom.linesThrough ω.1) ∩ geom.lines =
            (T ∩ geom.lines) ∩ geom.linesThrough ω.1 := by
          ext ℓ'
          simp only [Finset.mem_inter, PointRegularCliqueGeometry.mem_linesThrough_iff]
          tauto
        rw [hInterEq, ← List.append_assoc]
        exact geom.isLineSetVisible_restrict (by omega) ht hSt' hVisT hy₀_sing
      have hEqAssoc : wlColor G (pins ++ (stepPins ω ++ more)) x =
          wlColor G (pins ++ (stepPins ω ++ more)) y := by
        rwa [← List.append_assoc]
      have hℓ_in_restr : ℓ ∈ T ∩ geom.linesThrough ω.1 :=
        Finset.mem_inter.2 ⟨hℓT, (geom.mem_linesThrough_iff).2 hℓ_cond⟩
      rcases hWL.2 (stepPins ω ++ more) hEqAssoc (T ∩ geom.linesThrough ω.1) hVisRestr hℓ_in_restr
        with ⟨ℓ', hℓ'⟩
      rcases Finset.mem_inter.1 hℓ' with ⟨hℓ'S, hℓ'TR⟩
      rcases Finset.mem_inter.1 hℓ'TR with ⟨hℓ'T, hℓ'Ly₀⟩
      exact ⟨ℓ', Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hℓ'S, hℓ'Ly₀⟩, hℓ'T⟩⟩
    · intro ω pins x y ℓ w S hne hundist' hWL hw
      rcases Finset.mem_sdiff.1 hw with ⟨hw_γ, hw_not_S⟩
      refine ⟨hw_not_S, fun more hEq'' T hVisT hwT => ?_⟩
      let pins' := (pins ++ stepPins ω) ++ more
      have hx₀_mem : (repPair ω.2).1 ∈ pins' := by dsimp [pins', stepPins]; simp
      have hx₁_mem : (repPair ω.2).2 ∈ pins' := by dsimp [pins', stepPins]; simp
      have hx₀_sing : IsSingleton (wlColor G pins') (repPair ω.2).1 :=
        wlColor_isSingleton_of_mem G hx₀_mem
      have hx₁_sing : IsSingleton (wlColor G pins') (repPair ω.2).2 :=
        wlColor_isSingleton_of_mem G hx₁_mem
      rcases hRepSpec ω.2 with ⟨hx₀ℓ₀, hx₁ℓ₀, hne_x01⟩
      have hAdj01 : G.Adj (repPair ω.2).1 (repPair ω.2).2 :=
        (geom.adj_iff_mem_line hne_x01).2 ⟨ω.2.1, ω.2.2, hx₀ℓ₀, hx₁ℓ₀⟩
      have hLineEq : geom.lineOfAdj hAdj01 = ω.2.1 :=
        (geom.lineOfAdj_unique hAdj01 ω.2.2 hx₀ℓ₀ hx₁ℓ₀).symm
      have hSt' : IsGraphStable G (wlColor G pins') := wlColor_stable G pins'
      have hℓ₀_vis : IsVisible (wlColor G pins') ω.2.1 := by
        rw [← hLineEq]
        exact geom.isVisible_lineOfAdj_of_isSingleton (by omega) ht hSt' hx₀_sing hx₁_sing hAdj01
      have hGammaSubLines : ∀ A : Finset (Finset V),
          relImage (Γ ω) (A ∩ geom.lines) = relImage (Γ ω) A ∧
          relImage (Γ ω) A ⊆ geom.lines := by
        intro A
        constructor
        · ext ℓ'
          simp only [relImage, Finset.mem_biUnion, Finset.mem_inter, Γ,
            PointRegularCliqueGeometry.mem_lineGamma_iff]
          constructor
          · rintro ⟨a, ⟨haA, _⟩, z, hz, haz, hℓ'z⟩
            exact ⟨a, haA, z, hz, haz, hℓ'z⟩
          · rintro ⟨a, haA, z, hz, haz, hℓ'z⟩
            have ha_lines : a ∈ geom.lines :=
              ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 haz).2).1
            exact ⟨a, ⟨haA, ha_lines⟩, z, hz, haz, hℓ'z⟩
        · intro ℓ' hℓ'
          simp only [relImage, Finset.mem_biUnion, Γ,
            PointRegularCliqueGeometry.mem_lineGamma_iff] at hℓ'
          rcases hℓ' with ⟨_, _, _, _, _, hℓ'z⟩
          exact ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'z).2).1
      have hVisSpread : VisL (wlColor G (pins ++ (stepPins ω ++ more))) (relImage (Γ ω) T) := by
        dsimp [VisL]
        rw [Finset.inter_eq_left.2 (hGammaSubLines T).2, ← (hGammaSubLines T).1,
          ← List.append_assoc]
        exact geom.isLineSetVisible_spread ht hSt' hVisT ω.2.2 hℓ₀_vis
      have hℓ_in_GT : ℓ ∈ relImage (Γ ω) T := by
        rw [relImage, Finset.mem_biUnion]
        exact ⟨w, hwT, (geom.lineGamma_symm ω.2.1 ℓ w).1 hw_γ⟩
      have hEqAssoc : wlColor G (pins ++ (stepPins ω ++ more)) x =
          wlColor G (pins ++ (stepPins ω ++ more)) y := by
        rwa [← List.append_assoc]
      rcases hWL.2 (stepPins ω ++ more) hEqAssoc (relImage (Γ ω) T) hVisSpread hℓ_in_GT
        with ⟨ℓ₁, hℓ₁⟩
      rcases Finset.mem_inter.1 hℓ₁ with ⟨hℓ₁S, hℓ₁GT⟩
      rw [relImage, Finset.mem_biUnion] at hℓ₁GT
      rcases hℓ₁GT with ⟨ℓ₂, hℓ₂T, h21⟩
      have hℓ₂GS : ℓ₂ ∈ relImage (Γ ω) S :=
        Finset.mem_biUnion.2 ⟨ℓ₁, hℓ₁S, (geom.lineGamma_symm ω.2.1 ℓ₂ ℓ₁).1 h21⟩
      exact ⟨ℓ₂, Finset.mem_inter.2 ⟨hℓ₂GS, hℓ₂T⟩⟩
  -- Verify numeric hypotheses of `exists_discrete_pins_of_progress`.
  have hWeightLB : ∀ (pins : List V) (x y : V),
      x ≠ y → wlColor G pins x = wlColor G pins y →
      1 / B ≤ pairWeight VisL geom.lines G pins x y := by
    intro pins x y hne hundist
    have h1 : (1 : ℝ) ≤ pairWeight VisL geom.lines G pins x y :=
      geom.one_le_pairWeight hm pins hne hundist
    have h1B : 1 / B ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
    exact h1B.trans h1
  have hPosLabel : ∀ (ω : Ω) (ℓ : Finset V), 0 < ρ ω ℓ → 4 * B ≤ ρ ω ℓ := by
    intro ω ℓ hpos
    dsimp [ρ] at hpos ⊢
    have hcond : ℓ ∈ geom.lines ∧ ω.1 ∈ ℓ := by
      by_contra hnc; simp [hnc] at hpos
    simp only [hcond, and_self, ↓reduceIte]
    have h12 : 4 * (3 : ℝ) ≤ (n : ℝ) / (t_min : ℝ) := by
      rw [le_div_iff₀ ht_pos]
      have hnat : 12 * t_min ≤ n := by
        have : 2 * t_min * 21 ≤ 2 * t_min ^ 2 := by nlinarith
        nlinarith [h2t2_lt_3n]
      exact_mod_cast hnat
    have hRatio : 4 * (9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2))) ≤ (n : ℝ) / (t_min : ℝ) := by
      have hrew : 4 * (9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2))) =
          (18 * (n : ℝ)) / ((t_min : ℝ) ^ 2) := by ring
      rw [hrew, div_le_div_iff₀ (sq_pos_of_pos ht_pos) ht_pos]
      have ht18 : (18 : ℝ) ≤ (t_min : ℝ) := by exact_mod_cast (show 18 ≤ t_min by omega)
      have hnt_pos : 0 < (n : ℝ) * (t_min : ℝ) := mul_pos hn_pos ht_pos
      have hident : (n : ℝ) * (t_min : ℝ) ^ 2 - 18 * (n : ℝ) * (t_min : ℝ) =
          ((n : ℝ) * (t_min : ℝ)) * ((t_min : ℝ) - 18) := by ring
      nlinarith [hnt_pos, ht18]
    dsimp [B, cliqueGeomParam]
    rw [mul_max_of_nonneg _ _ (by norm_num)]
    exact max_le h12 hRatio
  have hExpRho : ∀ ℓ ∈ geom.lines, 1 ≤ μ.expect (fun ω => ρ ω ℓ) := by
    intro ℓ hℓ
    have hrew : (fun ω : Ω => ρ ω ℓ) =
        (fun ω : Ω => if ω.1 ∈ ℓ then (n : ℝ) / (t_min : ℝ) else 0) := by
      funext ω; dsimp [ρ]; simp [hℓ]
    rw [hrew, hExpectFst (fun y₀ => if y₀ ∈ ℓ then (n : ℝ) / (t_min : ℝ) else 0)]
    have hsum : (∑ y₀ : V, if y₀ ∈ ℓ then (n : ℝ) / (t_min : ℝ) else 0) =
        (ℓ.card : ℝ) * ((n : ℝ) / (t_min : ℝ)) := by
      simp [Finset.sum_ite_mem, Finset.univ_inter, nsmul_eq_mul]
    rw [hsum]
    have hsimp : (ℓ.card : ℝ) * ((n : ℝ) / (t_min : ℝ)) / (n : ℝ) = (ℓ.card : ℝ) / (t_min : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt ht_pos]
    rw [hsimp, one_le_div ht_pos]
    exact_mod_cast (geom.line_card_ge ℓ hℓ)
  have hExpPair : ∀ ℓ ∈ geom.lines, ∀ ℓ' : Finset V, ℓ' ≠ ℓ →
      μ.expect (fun ω => ρ ω ℓ * ρ ω ℓ') ≤ B := by
    intro ℓ hℓ ℓ' hneL
    by_cases hℓ' : ℓ' ∈ geom.lines
    · have hrew : (fun ω : Ω => ρ ω ℓ * ρ ω ℓ') =
          (fun ω : Ω => if ω.1 ∈ ℓ ∩ ℓ' then ((n : ℝ) / (t_min : ℝ)) ^ 2 else 0) := by
        funext ω
        dsimp [ρ]
        by_cases h1 : ω.1 ∈ ℓ <;> by_cases h2 : ω.1 ∈ ℓ' <;>
          simp [hℓ, hℓ', h1, h2, sq]
      rw [hrew, hExpectFst (fun y₀ => if y₀ ∈ ℓ ∩ ℓ' then ((n : ℝ) / (t_min : ℝ)) ^ 2 else 0)]
      have hsum : (∑ y₀ : V, if y₀ ∈ ℓ ∩ ℓ' then ((n : ℝ) / (t_min : ℝ)) ^ 2 else 0) =
          ((ℓ ∩ ℓ').card : ℝ) * (((n : ℝ) / (t_min : ℝ)) ^ 2) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hinter_le1 : ((ℓ ∩ ℓ').card : ℝ) ≤ 1 := by
        exact_mod_cast (geom.pair_inter_le_one hℓ hℓ' hneL.symm)
      calc
        ((ℓ ∩ ℓ').card : ℝ) * (((n : ℝ) / (t_min : ℝ)) ^ 2) / (n : ℝ)
            ≤ 1 * (((n : ℝ) / (t_min : ℝ)) ^ 2) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hinter_le1 (sq_nonneg _)) (le_of_lt hn_pos)
        _ = (n : ℝ) / ((t_min : ℝ) ^ 2) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt ht_pos]
        _ ≤ 9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) (by positivity)]
          nlinarith [hn_pos, sq_pos_of_pos ht_pos]
        _ ≤ B := hB_ge_ratio
    · have hzero : (fun ω : Ω => ρ ω ℓ * ρ ω ℓ') = fun _ => 0 := by
        funext ω; dsimp [ρ]; simp [hℓ']
      rw [hzero, μ.expect_const]
      linarith
  have hExpSq : ∀ ℓ ∈ geom.lines, η * μ.expect (fun ω => (ρ ω ℓ) ^ 2) ≤ B := by
    intro ℓ hℓ
    have hrew : (fun ω : Ω => (ρ ω ℓ) ^ 2) =
        (fun ω : Ω => if ω.1 ∈ ℓ then ((n : ℝ) / (t_min : ℝ)) ^ 2 else 0) := by
      funext ω
      dsimp [ρ]
      by_cases h1 : ω.1 ∈ ℓ <;> simp [hℓ, h1]
    rw [hrew, hExpectFst (fun y₀ => if y₀ ∈ ℓ then ((n : ℝ) / (t_min : ℝ)) ^ 2 else 0)]
    have hsum : (∑ y₀ : V, if y₀ ∈ ℓ then ((n : ℝ) / (t_min : ℝ)) ^ 2 else 0) =
        (ℓ.card : ℝ) * (((n : ℝ) / (t_min : ℝ)) ^ 2) := by
      simp [Finset.sum_ite_mem, Finset.univ_inter, nsmul_eq_mul]
    rw [hsum]
    have hIncNat : (m - 2) * ℓ.card ≤ L := by
      have h1 := geom.one_add_mul_card_le_lines_card hℓ
      have h2 : (m - 2) * ℓ.card ≤ (m - 1) * ℓ.card := Nat.mul_le_mul_right _ (by omega)
      dsimp [L]; omega
    have hIncReal : ((m - 2 : ℕ) : ℝ) * (ℓ.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hIncNat
    have hFracLe1 : η * (ℓ.card : ℝ) ≤ 1 := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_le_one hL_pos]
      exact hIncReal
    calc
      η * ((ℓ.card : ℝ) * (((n : ℝ) / (t_min : ℝ)) ^ 2) / (n : ℝ))
          = (η * (ℓ.card : ℝ)) * ((n : ℝ) / ((t_min : ℝ) ^ 2)) := by
            field_simp [ne_of_gt hn_pos, ne_of_gt ht_pos]
      _ ≤ 1 * ((n : ℝ) / ((t_min : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hFracLe1 (by positivity)
      _ ≤ 9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2)) := by
        rw [one_mul, div_le_div_iff₀ (sq_pos_of_pos ht_pos) (by positivity)]
        nlinarith [hn_pos, sq_pos_of_pos ht_pos]
      _ ≤ B := hB_ge_ratio
  have hExpReach : ∀ ℓ ∈ geom.lines,
      (D : ℝ) / B ≤ μ.expect (fun ω => (((Γ ω ℓ ∩ geom.lines).erase ℓ).card : ℝ)) := by
    intro ℓ hℓ
    have hrew : (fun ω : Ω => (((Γ ω ℓ ∩ geom.lines).erase ℓ).card : ℝ)) =
        (fun ω : Ω => (((geom.lineGamma ω.2.1 ℓ).erase ℓ).card : ℝ)) := by
      funext ω
      have hSub : geom.lineGamma ω.2.1 ℓ ⊆ geom.lines := by
        intro ℓ' hℓ'
        rcases geom.mem_lineGamma_iff.1 hℓ' with ⟨_, _, _, h₂⟩
        exact ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 h₂).2).1
      rw [Finset.inter_eq_left.2 hSub]
    rw [hrew, hExpectSnd (fun ℓ₀ => (((geom.lineGamma ℓ₀ ℓ).erase ℓ).card : ℝ))]
    -- The lines `ℓ₀ ∈ geom.lines` meeting `ℓ` with `ℓ₀ ≠ ℓ` are disjointly indexed by `v ∈ ℓ`.
    let meetLines := ℓ.biUnion (fun v => (geom.linesThrough v).erase ℓ)
    have hSubMeet : meetLines ⊆ geom.lines := by
      intro ℓ₀ hℓ₀
      rcases Finset.mem_biUnion.1 hℓ₀ with ⟨v, _, hvL⟩
      exact ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hvL).2).1
    have hpdisj : Set.PairwiseDisjoint (ℓ : Set V) (fun v => (geom.linesThrough v).erase ℓ) := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint ((geom.linesThrough u₁).erase ℓ) ((geom.linesThrough u₂).erase ℓ)
      rw [Finset.disjoint_left]
      intro ℓ₀ h₁ h₂
      have hneL : ℓ₀ ≠ ℓ := (Finset.mem_erase.1 h₁).1
      have hℓ₀_mem : ℓ₀ ∈ geom.lines :=
        ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 h₁).2).1
      have hu₁' : u₁ ∈ ℓ₀ :=
        ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 h₁).2).2
      have hu₂' : u₂ ∈ ℓ₀ :=
        ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 h₂).2).2
      exact hneL (geom.eq_of_mem_of_mem hℓ₀_mem hℓ hne hu₁' hu₂' hu₁ hu₂)
    have hMeetCard : meetLines.card = (m - 1) * ℓ.card := by
      dsimp [meetLines]
      rw [Finset.card_biUnion hpdisj]
      have hterm : ∀ v ∈ ℓ, ((geom.linesThrough v).erase ℓ).card = m - 1 := by
        intro v hv
        rw [Finset.card_erase_of_mem ((geom.mem_linesThrough_iff).2 ⟨hℓ, hv⟩),
          geom.card_linesThrough v]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hEachMeet : ∀ ℓ₀ ∈ meetLines, ((geom.lineGamma ℓ₀ ℓ).erase ℓ).card = m - 2 := by
      intro ℓ₀ hℓ₀
      rcases Finset.mem_biUnion.1 hℓ₀ with ⟨v, hvℓ, hvL₀⟩
      have hne0 : ℓ₀ ≠ ℓ := (Finset.mem_erase.1 hvL₀).1
      have hℓ₀_mem : ℓ₀ ∈ geom.lines :=
        ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hvL₀).2).1
      have hvℓ₀ : v ∈ ℓ₀ :=
        ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hvL₀).2).2
      have hℓ_in_er : ℓ ∈ (geom.linesThrough v).erase ℓ₀ :=
        Finset.mem_erase.2 ⟨hne0.symm, (geom.mem_linesThrough_iff).2 ⟨hℓ, hvℓ⟩⟩
      rw [geom.lineGamma_eq_of_mem hℓ₀_mem hvℓ₀ hℓ_in_er,
        Finset.card_erase_of_mem hℓ_in_er,
        Finset.card_erase_of_mem ((geom.mem_linesThrough_iff).2 ⟨hℓ₀_mem, hvℓ₀⟩),
        geom.card_linesThrough v]
      omega
    have hSumLB : (((m - 1 : ℕ) : ℝ) * (ℓ.card : ℝ) * ((m - 2 : ℕ) : ℝ)) ≤
        ∑ ℓ₀ ∈ geom.lines, (((geom.lineGamma ℓ₀ ℓ).erase ℓ).card : ℝ) := by
      calc
        ((m - 1 : ℕ) : ℝ) * (ℓ.card : ℝ) * ((m - 2 : ℕ) : ℝ)
            = (meetLines.card : ℝ) * ((m - 2 : ℕ) : ℝ) := by
              rw [hMeetCard, Nat.cast_mul]
        _ = ∑ _ℓ₀ ∈ meetLines, ((m - 2 : ℕ) : ℝ) := by simp
        _ = ∑ ℓ₀ ∈ meetLines, (((geom.lineGamma ℓ₀ ℓ).erase ℓ).card : ℝ) := by
          refine Finset.sum_congr rfl fun ℓ₀ hℓ₀ => ?_
          exact_mod_cast (hEachMeet ℓ₀ hℓ₀).symm
        _ ≤ ∑ ℓ₀ ∈ geom.lines, (((geom.lineGamma ℓ₀ ℓ).erase ℓ).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubMeet (fun _ _ _ => by positivity)
    have hL_ub : (L : ℝ) * (t_min : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
      exact_mod_cast geom.lines_card_mul_tmin_le
    have hCardGe : (t_min : ℝ) ≤ (ℓ.card : ℝ) := by exact_mod_cast (geom.line_card_ge ℓ hℓ)
    have hm_le_3m2 : (m : ℝ) ≤ 3 * ((m - 2 : ℕ) : ℝ) := by
      have hnat : m ≤ 3 * (m - 2) := by omega
      exact_mod_cast hnat
    have hB_pos : 0 < B := by linarith
    rw [div_le_div_iff₀ hB_pos hL_pos]
    have hD_eq : (D : ℝ) = ((m - 1 : ℕ) : ℝ) := rfl
    rw [hD_eq]
    have hChain : ((m - 1 : ℕ) : ℝ) * (L : ℝ) ≤
        (((m - 1 : ℕ) : ℝ) * (ℓ.card : ℝ) * ((m - 2 : ℕ) : ℝ)) * B := by
      have h9 : 9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2)) ≤ B := hB_ge_ratio
      have h3 : 3 * (n : ℝ) / ((t_min : ℝ) ^ 2) ≤ B := by
        have : 3 * (n : ℝ) / ((t_min : ℝ) ^ 2) ≤ 9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) (by positivity)]
          nlinarith [hn_pos, sq_pos_of_pos ht_pos]
        exact this.trans h9
      have hStep1 : (L : ℝ) ≤ 3 * ((m - 2 : ℕ) : ℝ) * (n : ℝ) / (t_min : ℝ) := by
        rw [le_div_iff₀ ht_pos]
        calc
          (L : ℝ) * (t_min : ℝ) ≤ (n : ℝ) * (m : ℝ) := hL_ub
          _ ≤ (n : ℝ) * (3 * ((m - 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_le_3m2 (le_of_lt hn_pos)
          _ = 3 * ((m - 2 : ℕ) : ℝ) * (n : ℝ) := by ring
      have hStep2 : 3 * ((m - 2 : ℕ) : ℝ) * (n : ℝ) / (t_min : ℝ) ≤
          (ℓ.card : ℝ) * ((m - 2 : ℕ) : ℝ) * B := by
        calc
          3 * ((m - 2 : ℕ) : ℝ) * (n : ℝ) / (t_min : ℝ)
              = (t_min : ℝ) * ((m - 2 : ℕ) : ℝ) * (3 * (n : ℝ) / ((t_min : ℝ) ^ 2)) := by
                field_simp [ne_of_gt ht_pos]
          _ ≤ (ℓ.card : ℝ) * ((m - 2 : ℕ) : ℝ) * B := by
            have hA : (t_min : ℝ) * ((m - 2 : ℕ) : ℝ) ≤ (ℓ.card : ℝ) * ((m - 2 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hCardGe (le_of_lt hm2_pos)
            exact mul_le_mul hA h3 (by positivity) (by positivity)
      have hm1_nonneg : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
      calc
        ((m - 1 : ℕ) : ℝ) * (L : ℝ)
            ≤ ((m - 1 : ℕ) : ℝ) * ((ℓ.card : ℝ) * ((m - 2 : ℕ) : ℝ) * B) :=
              mul_le_mul_of_nonneg_left (hStep1.trans hStep2) hm1_nonneg
        _ = (((m - 1 : ℕ) : ℝ) * (ℓ.card : ℝ) * ((m - 2 : ℕ) : ℝ)) * B := by ring
    exact hChain.trans (mul_le_mul_of_nonneg_right hSumLB (le_of_lt hB_pos))
  have hExpOverlap : ∀ ℓ ∈ geom.lines, ∀ ℓ' : Finset V, ℓ' ≠ ℓ →
      μ.expect (fun ω => ((Γ ω ℓ ∩ Γ ω ℓ').card : ℝ)) ≤ η * (D : ℝ) := by
    intro ℓ hℓ ℓ' hneL
    dsimp [Γ]
    rw [hExpectSnd (fun ℓ₀ => ((geom.lineGamma ℓ₀ ℓ ∩ geom.lineGamma ℓ₀ ℓ').card : ℝ))]
    by_cases hℓ' : ℓ' ∈ geom.lines
    · by_cases hInter : (ℓ ∩ ℓ').Nonempty
      · rcases hInter with ⟨v, hv⟩
        rcases Finset.mem_inter.1 hv with ⟨hvℓ, hvℓ'⟩
        let cand := ((geom.linesThrough v).erase ℓ).erase ℓ'
        have hCandCard : cand.card = m - 2 := by
          have hv1 : ℓ ∈ geom.linesThrough v :=
            (geom.mem_linesThrough_iff).2 ⟨hℓ, hvℓ⟩
          have hv2 : ℓ' ∈ (geom.linesThrough v).erase ℓ :=
            Finset.mem_erase.2 ⟨hneL, (geom.mem_linesThrough_iff).2 ⟨hℓ', hvℓ'⟩⟩
          rw [Finset.card_erase_of_mem hv2, Finset.card_erase_of_mem hv1, geom.card_linesThrough v]
          omega
        have hZeroOutside : ∀ ℓ₀ ∈ geom.lines, ℓ₀ ∉ cand →
            (geom.lineGamma ℓ₀ ℓ ∩ geom.lineGamma ℓ₀ ℓ').card = 0 := by
          intro ℓ₀ hℓ₀ hNotCand
          rw [Finset.card_eq_zero]
          refine Finset.eq_empty_of_forall_notMem fun ℓ'' hmem => ?_
          rcases Finset.mem_inter.1 hmem with ⟨h1, h2⟩
          rcases geom.mem_lineGamma_iff.1 h1 with ⟨u₁, hu₁ℓ₀, hℓu₁, _⟩
          rcases geom.mem_lineGamma_iff.1 h2 with ⟨u₂, hu₂ℓ₀, hℓ'u₂, _⟩
          have hne01 : ℓ ≠ ℓ₀ := (Finset.mem_erase.1 hℓu₁).1
          have hne02 : ℓ' ≠ ℓ₀ := (Finset.mem_erase.1 hℓ'u₂).1
          have hu₁ℓ : u₁ ∈ ℓ :=
            ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓu₁).2).2
          have hu₂ℓ' : u₂ ∈ ℓ' :=
            ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'u₂).2).2
          have hu12 : u₁ = u₂ := by
            by_contra hneU
            -- Look at `ℓ''` passing through both `u₁` and `u₂`? Wait: `h1` and `h2` give `ℓ''` in
            -- `(linesThrough u₁).erase ℓ₀` and `(linesThrough u₂).erase ℓ₀`!
            rcases geom.mem_lineGamma_iff.1 h1 with ⟨w₁, hw₁ℓ₀, hℓw₁, hℓ''w₁⟩
            rcases geom.mem_lineGamma_iff.1 h2 with ⟨w₂, hw₂ℓ₀, hℓ'w₂, hℓ''w₂⟩
            by_cases hw12 : w₁ = w₂
            · have hw₁_in : w₁ ∈ ℓ ∩ ℓ' := Finset.mem_inter.2
                ⟨((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓw₁).2).2,
                 hw12 ▸ ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'w₂).2).2⟩
              have hw₁_eq_v : w₁ = v := by
                by_contra hnev
                exact hneL.symm (geom.eq_of_mem_of_mem hℓ hℓ' hnev
                  (Finset.mem_inter.1 hw₁_in).1 hvℓ (Finset.mem_inter.1 hw₁_in).2 hvℓ')
              apply hNotCand
              exact Finset.mem_erase.2 ⟨hne02.symm, Finset.mem_erase.2 ⟨hne01.symm,
                (geom.mem_linesThrough_iff).2 ⟨hℓ₀, hw₁_eq_v ▸ hw₁ℓ₀⟩⟩⟩
            · have hne'' : ℓ'' ≠ ℓ₀ := (Finset.mem_erase.1 hℓ''w₁).1
              have hℓ''_mem : ℓ'' ∈ geom.lines :=
                ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ''w₁).2).1
              have hw₁'' : w₁ ∈ ℓ'' :=
                ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ''w₁).2).2
              have hw₂'' : w₂ ∈ ℓ'' :=
                ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ''w₂).2).2
              exact hne'' (geom.eq_of_mem_of_mem hℓ''_mem hℓ₀ hw12 hw₁'' hw₂'' hw₁ℓ₀ hw₂ℓ₀)
          have hu₁_in : u₁ ∈ ℓ ∩ ℓ' := Finset.mem_inter.2 ⟨hu₁ℓ, hu12 ▸ hu₂ℓ'⟩
          have hu₁_eq_v : u₁ = v := by
            by_contra hnev
            exact hneL.symm (geom.eq_of_mem_of_mem hℓ hℓ' hnev
              (Finset.mem_inter.1 hu₁_in).1 hvℓ (Finset.mem_inter.1 hu₁_in).2 hvℓ')
          apply hNotCand
          exact Finset.mem_erase.2 ⟨hne02.symm, Finset.mem_erase.2 ⟨hne01.symm,
            (geom.mem_linesThrough_iff).2 ⟨hℓ₀, hu₁_eq_v ▸ hu₁ℓ₀⟩⟩⟩
        have hCandSub : cand ⊆ geom.lines :=
          (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
        have hSumUB : ∑ ℓ₀ ∈ geom.lines, ((geom.lineGamma ℓ₀ ℓ ∩ geom.lineGamma ℓ₀ ℓ').card : ℝ) ≤
            ((m - 2 : ℕ) : ℝ) * (D : ℝ) := by
          rw [← Finset.sum_subset hCandSub]
          · calc
              ∑ ℓ₀ ∈ cand, ((geom.lineGamma ℓ₀ ℓ ∩ geom.lineGamma ℓ₀ ℓ').card : ℝ)
                  ≤ ∑ _ℓ₀ ∈ cand, (D : ℝ) := by
                    refine Finset.sum_le_sum fun ℓ₀ hℓ₀c => ?_
                    have hle : (geom.lineGamma ℓ₀ ℓ ∩ geom.lineGamma ℓ₀ ℓ').card ≤ D :=
                      (Finset.card_le_card Finset.inter_subset_left).trans
                        (geom.card_lineGamma_le (hCandSub hℓ₀c) ℓ)
                    exact_mod_cast hle
              _ = (cand.card : ℝ) * (D : ℝ) := by simp
              _ = ((m - 2 : ℕ) : ℝ) * (D : ℝ) := by rw [hCandCard]
          · intro ℓ₀ hℓ₀ hNot
            exact_mod_cast hZeroOutside ℓ₀ hℓ₀ hNot
        calc
          (∑ ℓ₀ ∈ geom.lines, ((geom.lineGamma ℓ₀ ℓ ∩ geom.lineGamma ℓ₀ ℓ').card : ℝ)) / (L : ℝ)
              ≤ (((m - 2 : ℕ) : ℝ) * (D : ℝ)) / (L : ℝ) :=
                div_le_div_of_nonneg_right hSumUB (le_of_lt hL_pos)
          _ = η * (D : ℝ) := by dsimp [η]; ring
      · have hZero : ∀ ℓ₀ ∈ geom.lines,
            (geom.lineGamma ℓ₀ ℓ ∩ geom.lineGamma ℓ₀ ℓ').card = 0 := by
          intro ℓ₀ hℓ₀
          rw [Finset.card_eq_zero]
          refine Finset.eq_empty_of_forall_notMem fun ℓ'' hmem => ?_
          rcases Finset.mem_inter.1 hmem with ⟨h1, h2⟩
          rcases geom.mem_lineGamma_iff.1 h1 with ⟨w₁, hw₁ℓ₀, hℓw₁, hℓ''w₁⟩
          rcases geom.mem_lineGamma_iff.1 h2 with ⟨w₂, hw₂ℓ₀, hℓ'w₂, hℓ''w₂⟩
          have hw12 : w₁ = w₂ := by
            by_contra hneW
            have hne'' : ℓ'' ≠ ℓ₀ := (Finset.mem_erase.1 hℓ''w₁).1
            have hℓ''_mem : ℓ'' ∈ geom.lines :=
              ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ''w₁).2).1
            have hw₁'' : w₁ ∈ ℓ'' :=
              ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ''w₁).2).2
            have hw₂'' : w₂ ∈ ℓ'' :=
              ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ''w₂).2).2
            exact hne'' (geom.eq_of_mem_of_mem hℓ''_mem hℓ₀ hneW hw₁'' hw₂'' hw₁ℓ₀ hw₂ℓ₀)
          have hw₁ℓ : w₁ ∈ ℓ :=
            ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓw₁).2).2
          have hw₁ℓ' : w₁ ∈ ℓ' := hw12 ▸
            ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 hℓ'w₂).2).2
          exact hInter ⟨w₁, Finset.mem_inter.2 ⟨hw₁ℓ, hw₁ℓ'⟩⟩
        have hSum0 : ∑ ℓ₀ ∈ geom.lines,
            ((geom.lineGamma ℓ₀ ℓ ∩ geom.lineGamma ℓ₀ ℓ').card : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun ℓ₀ hℓ₀ => ?_
          exact_mod_cast hZero ℓ₀ hℓ₀
        rw [hSum0, zero_div]
        positivity
    · have hEmpty : ∀ ℓ₀ ∈ geom.lines, geom.lineGamma ℓ₀ ℓ' = ∅ := by
        intro ℓ₀ _
        refine Finset.eq_empty_of_forall_notMem fun ℓ'' hmem => ?_
        rcases geom.mem_lineGamma_iff.1 hmem with ⟨_, _, h₁, _⟩
        exact hℓ' ((geom.mem_linesThrough_iff).1 (Finset.mem_erase.1 h₁).2).1
      have hSum0 : ∑ ℓ₀ ∈ geom.lines,
          ((geom.lineGamma ℓ₀ ℓ ∩ geom.lineGamma ℓ₀ ℓ').card : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun ℓ₀ hℓ₀ => ?_
        rw [hEmpty ℓ₀ hℓ₀, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
      rw [hSum0, zero_div]
      positivity
  have hStepLen : ∀ ω : Ω, (stepPins ω).length ≤ 3 := fun _ => le_rfl
  rcases exists_discrete_pins_of_progress μ VisL geom.lines G stepPins ρ Γ D 3 B η
      hCardV2 hLinesNe hB2 hη_pos hStepLen hRules hWeightLB hPosLabel hExpRho hExpPair hExpSq
      hExpReach hExpOverlap with ⟨pins, hlen, hDisc⟩
  refine ⟨pins, ?_, hDisc⟩
  -- Compare `2 * B * L * n^2` with `2 * B * n^3` using `L < n`.
  have hL_le_n : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hLltN)
  have hArgPos : 0 < 2 * B * (L : ℝ) * ((n : ℝ) ^ 2) := by positivity
  have hArgLe : 2 * B * (L : ℝ) * ((n : ℝ) ^ 2) ≤ 2 * B * ((n : ℝ) ^ 3) := by
    have : 2 * B * ((n : ℝ) ^ 3) - 2 * B * (L : ℝ) * ((n : ℝ) ^ 2) =
        2 * B * ((n : ℝ) ^ 2) * ((n : ℝ) - (L : ℝ)) := by ring
    have hB2n : 0 < 2 * B * ((n : ℝ) ^ 2) := by positivity
    nlinarith [hL_le_n, hB2n]
  have hLogLe : Real.log (2 * B * (L : ℝ) * ((n : ℝ) ^ 2)) ≤
      Real.log (2 * B * ((n : ℝ) ^ 3)) := Real.log_le_log hArgPos hArgLe
  have h64_nonneg : (0 : ℝ) ≤ 64 * B ^ 4 := by positivity
  have hFloorLe :
      Nat.floor (64 * B ^ 4 * Real.log (2 * B * (L : ℝ) * ((n : ℝ) ^ 2))) ≤
      Nat.floor (64 * B ^ 4 * Real.log (2 * B * ((n : ℝ) ^ 3))) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hLogLe h64_nonneg)
  dsimp only [cliqueGeomPinBound]
  change pins.length ≤ 3 * (Nat.floor (64 * B ^ 4 * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1)
  have hlen' : pins.length ≤
      3 * (Nat.floor (64 * B ^ 4 * Real.log (2 * B * (L : ℝ) * ((n : ℝ) ^ 2))) + 1) := hlen
  omega



end TruthMines.CliqueGeometrySplitting
