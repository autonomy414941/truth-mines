module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.FreeMaxwellPlaquetteCovariance

/-!
# Finite-Tile Free-Maxwell Projection, Infinite-Volume Fourier Comparison, and Spanning-Tree Bounds

Constructs the finite 4D box geometry `BoxSite m`, `BoxLink m`, `BoxPlaquette m` (`m : Fin 4 → ℕ`),
the coordinate-ordered spanning tree `isBoxTreeLink`, the finite-tile orthogonal projection
`boxMaxwellProj m` onto `im(d_B)`, and the infinite-volume 4D Fourier Maxwell operator
`infMaxwellBoxOp m` restricted to `BoxPlaquette m`, proving:

1. **Exact Tree Dimension & `O(n³)` Boundary Euler Trace Cancellation**:
   - `card_boxNonTreeLink_cast`: `(card (BoxNonTreeLink m) : ℝ) = card (BoxLink m) - card (BoxSite m) + 1`
   - `boxEuler_boundary_deficit_le`: `(|E_B| - |V_B| + 1) - |P_B| / 2 ≤ 16 * n³ + 1` for `m ν ≤ 2n`.
2. **3-Strip Tree-Gauge Telescoping (Linear `ℝ` and Unitary `SU(N)`, `1 ≤ m ν ≤ 2n`)**:
   - `boxNonTree_coord_sq_le`: `(ξ e)² ≤ 6n * ∑ p, (d_B ξ p)²` for `ξ|_{T_B} = 0` (`ker d_{B, nonTree} = ⊥`)
   - `boxNonTree_unitary_hsNormSq_le`: `‖1 - U e‖_HS² ≤ 6n * ∑ p, ‖1 - U_p‖_HS²` for `U|_{T_B} = 1`.
3. **Finite-Tile vs. Infinite-Volume 4D Maxwell Positive-Semidefinite Comparison**:
   - `0 ≼ infMaxwellBoxOp m ≼ boxMaxwellProj m` via `projection_domination_of_range_subset`,
     diagonal `(infMaxwellBoxOp m e_p) p = 1 / 2`, and axial entry
     `(infMaxwellBoxOp m e_{q(x)}) (p(x)) = freeMaxwellAxialPropagator r`.
   - `sum_abs_boxMaxwellProj_sub_propagator_le`: Cauchy–Schwarz on `P_B - Q_∞ ≽ 0` bounds the
     **total sum** of `|(P_B)_{p(x), q(x)} - freeMaxwellAxialPropagator r|` over all valid box axial
     pair base sites `x ∈ boxAxialSites m r` (`1 ≤ m ν ≤ 2n`) by `16 * n³ + 1` (pointwise
     discrepancies near box boundaries/corners need not vanish; combined with `card_boxAxialSites_ge`
     giving `n⁴ / 8 ≤ (boxAxialSites m r).card` when `4 ≤ n`, `4 * r ≤ n`, and `n ≤ m ν`, this yields
     an `O(1 / n)` average discrepancy across `boxAxialSites m r`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Filter Topology Set Finset Matrix
open scoped BigOperators Matrix ENNReal

private theorem fin4_cases (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
  revert μ; decide

/-! ## Section 1: Finite 4D Box Sites, Links, Plaquettes, and Boundary Euler Cancellation -/

/-- Vertices of a finite 4D hyperrectangle `∏_{ν=0}^3 {0, …, m_ν - 1}`. -/
abbrev BoxSite (m : Fin 4 → ℕ) := ∀ ν : Fin 4, Fin (m ν)

/-- Internal directed links `(y, μ)` of the finite 4D box (`y_μ + 1 < m_μ`). -/
abbrev BoxLink (m : Fin 4 → ℕ) :=
  { e : BoxSite m × Fin 4 // (e.1 e.2 : ℕ) + 1 < m e.2 }

/-- Internal oriented plaquettes `(y, μ, ν)` (`μ < ν`) of the finite 4D box
(`y_μ + 1 < m_μ` and `y_ν + 1 < m_ν`). -/
abbrev BoxPlaquette (m : Fin 4 → ℕ) :=
  { p : BoxSite m × (Fin 4 × Fin 4) //
    p.2.1 < p.2.2 ∧ (p.1 p.2.1 : ℕ) + 1 < m p.2.1 ∧ (p.1 p.2.2 : ℕ) + 1 < m p.2.2 }

/-- Forward unit shift `y + e_μ` inside `BoxSite m` when `(y μ : ℕ) + 1 < m μ`. -/
def boxShift {m : Fin 4 → ℕ} (y : BoxSite m) (μ : Fin 4) (h : (y μ : ℕ) + 1 < m μ) :
    BoxSite m :=
  Function.update y μ ⟨(y μ : ℕ) + 1, h⟩

theorem boxShift_apply_eq {m : Fin 4 → ℕ} (y : BoxSite m) (μ : Fin 4)
    (h : (y μ : ℕ) + 1 < m μ) :
    ((boxShift y μ h μ : Fin (m μ)) : ℕ) = (y μ : ℕ) + 1 := by
  simp [boxShift]

theorem boxShift_apply_ne {m : Fin 4 → ℕ} (y : BoxSite m) {μ ν : Fin 4}
    (h : (y μ : ℕ) + 1 < m μ) (hν : ν ≠ μ) :
    boxShift y μ h ν = y ν := by
  simp [boxShift, hν]

theorem boxShift_comm {m : Fin 4 → ℕ} (y : BoxSite m) {μ ν : Fin 4} (hne : μ ≠ ν)
    (hμ : (y μ : ℕ) + 1 < m μ) (hν : (y ν : ℕ) + 1 < m ν) :
    have hν' : ((boxShift y μ hμ ν : Fin (m ν)) : ℕ) + 1 < m ν := by
      rwa [boxShift_apply_ne y hμ hne.symm]
    have hμ' : ((boxShift y ν hν μ : Fin (m μ)) : ℕ) + 1 < m μ := by
      rwa [boxShift_apply_ne y hν hne]
    boxShift (boxShift y μ hμ) ν hν' = boxShift (boxShift y ν hν) μ hμ' := by
  intro hν' hμ'
  ext ρ
  by_cases hρμ : ρ = μ
  · subst hρμ
    simp [boxShift, hne]
  · by_cases hρν : ρ = ν
    · subst hρν
      simp [boxShift, Ne.symm hne]
    · simp [boxShift, hρμ, hρν]

/-- The four constituent `BoxLink m` edges `(e₁, e₂, e₃, e₄)` of an internal box plaquette
`p = (y, μ, ν)` (`U_p = U(e₁) * U(e₂) * U(e₃)⁻¹ * U(e₄)⁻¹`). -/
def boxPlaquetteLink1 {m : Fin 4 → ℕ} (p : BoxPlaquette m) : BoxLink m :=
  ⟨(p.1.1, p.1.2.1), p.2.2.1⟩

def boxPlaquetteLink2 {m : Fin 4 → ℕ} (p : BoxPlaquette m) : BoxLink m :=
  ⟨(boxShift p.1.1 p.1.2.1 p.2.2.1, p.1.2.2), by
    dsimp only
    rw [boxShift_apply_ne p.1.1 p.2.2.1 (ne_of_gt p.2.1)]
    exact p.2.2.2⟩

def boxPlaquetteLink3 {m : Fin 4 → ℕ} (p : BoxPlaquette m) : BoxLink m :=
  ⟨(boxShift p.1.1 p.1.2.2 p.2.2.2, p.1.2.1), by
    dsimp only
    rw [boxShift_apply_ne p.1.1 p.2.2.2 (ne_of_lt p.2.1)]
    exact p.2.2.1⟩

def boxPlaquetteLink4 {m : Fin 4 → ℕ} (p : BoxPlaquette m) : BoxLink m :=
  ⟨(p.1.1, p.1.2.2), p.2.2.2⟩

/-- Real 1-cochain coboundary `d_B : (BoxLink m → ℝ) → (BoxPlaquette m → ℝ)`. -/
def boxCoboundary (m : Fin 4 → ℕ) (ξ : BoxLink m → ℝ) (p : BoxPlaquette m) : ℝ :=
  ξ (boxPlaquetteLink1 p) + ξ (boxPlaquetteLink2 p) -
    ξ (boxPlaquetteLink3 p) - ξ (boxPlaquetteLink4 p)

/-- Oriented `SU(N)` plaquette holonomy inside `BoxLink m → SUN N`. -/
def boxPlaquetteHolonomy {N : ℕ} (m : Fin 4 → ℕ) (U : BoxLink m → SUN N)
    (p : BoxPlaquette m) : SUN N :=
  U (boxPlaquetteLink1 p) * U (boxPlaquetteLink2 p) *
    (U (boxPlaquetteLink3 p))⁻¹ * (U (boxPlaquetteLink4 p))⁻¹

theorem card_boxSite_le {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, m ν ≤ 2 * n) :
    Fintype.card (BoxSite m) ≤ 16 * n ^ 4 := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Fin.prod_univ_four]
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
  calc
    m 0 * m 1 * m 2 * m 3
        ≤ (2 * n) * (2 * n) * (2 * n) * (2 * n) := by
          gcongr
    _ = 16 * n ^ 4 := by ring

theorem card_boxLink_le {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, m ν ≤ 2 * n) :
    Fintype.card (BoxLink m) ≤ 64 * n ^ 4 := by
  calc
    Fintype.card (BoxLink m) ≤ Fintype.card (BoxSite m × Fin 4) :=
      Fintype.card_subtype_le _
    _ = Fintype.card (BoxSite m) * 4 := by simp [Fintype.card_prod]
    _ ≤ (16 * n ^ 4) * 4 := Nat.mul_le_mul_right 4 (card_boxSite_le hm)
    _ = 64 * n ^ 4 := by ring

theorem card_boxPlaquette_le {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, m ν ≤ 2 * n) :
    Fintype.card (BoxPlaquette m) ≤ 96 * n ^ 4 := by
  let Plane := { q : Fin 4 × Fin 4 // q.1 < q.2 }
  have hplane_card : Fintype.card Plane = 6 := by decide
  have hinj : Function.Injective (fun p : BoxPlaquette m =>
      (p.1.1, (⟨p.1.2, p.2.1⟩ : Plane))) := by
    rintro ⟨⟨y₁, a₁, b₁⟩, h₁⟩ ⟨⟨y₂, a₂, b₂⟩, h₂⟩ heq
    cases heq
    rfl
  calc
    Fintype.card (BoxPlaquette m) ≤ Fintype.card (BoxSite m × Plane) :=
      Fintype.card_le_of_injective _ hinj
    _ = Fintype.card (BoxSite m) * 6 := by rw [Fintype.card_prod, hplane_card]
    _ ≤ (16 * n ^ 4) * 6 := Nat.mul_le_mul_right 6 (card_boxSite_le hm)
    _ = 96 * n ^ 4 := by ring

/-- **Site-by-Site `O(n³)` Boundary Euler Trace Cancellation**:
At every strictly interior site (`d(y) = 4` forward directions inside the box), the local deficit
`d(y) - 1 - (1 / 2) * C(d(y), 2) = 4 - 1 - 6 / 2 = 0` vanishes identically, while each of the at
most `4 * (2n)³ = 32 n³` upper-boundary sites contributes at most `1 / 2`. -/
theorem boxEuler_boundary_deficit_le {m : Fin 4 → ℕ} {n : ℕ}
    (_hm_pos : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n) :
    ((Fintype.card (BoxLink m) : ℝ) - (Fintype.card (BoxSite m) : ℝ) + 1) -
      (Fintype.card (BoxPlaquette m) : ℝ) / 2 ≤ 16 * (n : ℝ) ^ 3 + 1 := by
  classical
  let dirSet : BoxSite m → Finset (Fin 4) :=
    fun y => Finset.univ.filter fun μ : Fin 4 => (y μ : ℕ) + 1 < m μ
  -- Partition BoxLink m by base site y
  have hcard_link : Fintype.card (BoxLink m) = ∑ y : BoxSite m, (dirSet y).card := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun y _ => (Finset.card_filter _ _).symm
  -- Partition BoxPlaquette m by base site y: card at y is (dirSet y).card * ((dirSet y).card - 1) / 2
  let plaqAt : BoxSite m → Finset (Fin 4 × Fin 4) :=
    fun y => Finset.univ.filter fun q : Fin 4 × Fin 4 =>
      q.1 < q.2 ∧ q.1 ∈ dirSet y ∧ q.2 ∈ dirSet y
  have hcard_plaq : Fintype.card (BoxPlaquette m) = ∑ y : BoxSite m, (plaqAt y).card := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [dirSet]
  have hplaq_choose : ∀ y : BoxSite m,
      2 * (plaqAt y).card = (dirSet y).card * ((dirSet y).card - 1) := by
    intro y
    let ltSet := (dirSet y ×ˢ dirSet y).filter fun q : Fin 4 × Fin 4 => q.1 < q.2
    let gtSet := (dirSet y ×ˢ dirSet y).filter fun q : Fin 4 × Fin 4 => q.2 < q.1
    have hlt_eq : plaqAt y = ltSet := by
      ext ⟨a, b⟩
      simp only [plaqAt, ltSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_product, true_and]
      tauto
    have hswap : ltSet.card = gtSet.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
      · intro ⟨a, b⟩ h; simp only [gtSet, Finset.mem_filter, Finset.mem_product] at h
        exact ⟨(b, a), by simp [ltSet, h.1.1, h.1.2, h.2], rfl⟩
    have hunion : (dirSet y).offDiag = ltSet ∪ gtSet := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_union, ltSet, gtSet, Finset.mem_filter,
        Finset.mem_product]
      constructor
      · rintro ⟨ha, hb, hab⟩
        rcases lt_or_gt_of_ne hab with h | h
        · exact Or.inl ⟨⟨ha, hb⟩, h⟩
        · exact Or.inr ⟨⟨ha, hb⟩, h⟩
      · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
        · exact ⟨ha, hb, ne_of_lt h⟩
        · exact ⟨ha, hb, ne_of_gt h⟩
    have hdisj : Disjoint ltSet gtSet := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [ltSet, gtSet, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    have hoff : (dirSet y).offDiag.card = (dirSet y).card * ((dirSet y).card - 1) := by
      rw [Finset.offDiag_card]
      cases (dirSet y).card with
      | zero => rfl
      | succ k =>
          have h1 : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
          simpa using h1
    rw [hlt_eq, ← hoff, hunion, Finset.card_union_of_disjoint hdisj, ← hswap, two_mul]
  -- Pointwise local deficit bound at every y : BoxSite m
  let locDef : BoxSite m → ℝ := fun y =>
    ((dirSet y).card : ℝ) - 1 - ((plaqAt y).card : ℝ) / 2
  have hsum_def : ((Fintype.card (BoxLink m) : ℝ) - (Fintype.card (BoxSite m) : ℝ) + 1) -
      (Fintype.card (BoxPlaquette m) : ℝ) / 2 =
      1 + ∑ y : BoxSite m, locDef y := by
    rw [hcard_link, hcard_plaq]
    push_cast
    dsimp only [locDef]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hloc_int : ∀ y : BoxSite m, (dirSet y).card = 4 → locDef y = 0 := by
    intro y hd4
    have hp6 : (plaqAt y).card = 6 := by
      have h := hplaq_choose y
      rw [hd4] at h
      omega
    dsimp only [locDef]
    rw [hd4, hp6]
    norm_num
  have hloc_bdry : ∀ y : BoxSite m, (dirSet y).card < 4 → locDef y ≤ 1 / 2 := by
    intro y hd_lt
    have hp := hplaq_choose y
    dsimp only [locDef]
    interval_cases (dirSet y).card
    · have hp0 : (plaqAt y).card = 0 := by omega
      rw [hp0]; norm_num
    · have hp0 : (plaqAt y).card = 0 := by omega
      rw [hp0]; norm_num
    · have hp1 : (plaqAt y).card = 1 := by omega
      rw [hp1]; norm_num
    · have hp3 : (plaqAt y).card = 3 := by omega
      rw [hp3]; norm_num
  let Bdry : Finset (BoxSite m) := Finset.univ.filter fun y => (dirSet y).card < 4
  have hsum_le : (∑ y : BoxSite m, locDef y) ≤ (1 / 2 : ℝ) * (Bdry.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : BoxSite m => (dirSet y).card < 4)]
    have hnot : (∑ y ∈ Finset.univ.filter (fun y : BoxSite m => ¬ (dirSet y).card < 4), locDef y) = 0 := by
      refine Finset.sum_eq_zero fun y hy => hloc_int y ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
      have hle4 : (dirSet y).card ≤ 4 :=
        le_trans (Finset.card_le_univ _) (by simp)
      omega
    rw [hnot, add_zero]
    calc
      ∑ y ∈ Bdry, locDef y ≤ ∑ _y ∈ Bdry, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun y hy => hloc_bdry y (Finset.mem_filter.mp hy).2
      _ = (1 / 2 : ℝ) * (Bdry.card : ℝ) := by simp [mul_comm]
  -- Bound Bdry.card ≤ 32 * n ^ 3
  have hbdry_card : Bdry.card ≤ 32 * n ^ 3 := by
    let face : Fin 4 → Finset (BoxSite m) :=
      fun ν => Finset.univ.filter fun y : BoxSite m => ¬ ((y ν : ℕ) + 1 < m ν)
    have hsub : Bdry ⊆ Finset.univ.biUnion face := by
      intro y hy
      simp only [Bdry, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hne : dirSet y ≠ Finset.univ := by
        intro heq; rw [heq] at hy; simp at hy
      have hex : ∃ ν : Fin 4, ν ∉ dirSet y := by
        by_contra hall
        exact hne (Finset.eq_univ_iff_forall.mpr fun ν => by
          by_contra hnot; exact hall ⟨ν, hnot⟩)
      rcases hex with ⟨ν, hν⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, face, Finset.mem_filter]
      simp only [dirSet, Finset.mem_filter, Finset.mem_univ, true_and] at hν
      exact ⟨ν, hν⟩
    have hface_le : ∀ ν : Fin 4, (face ν).card ≤ (2 * n) ^ 3 := by
      intro ν
      have hinj_face : ∀ y₁ ∈ face ν, ∀ y₂ ∈ face ν,
          (fun i : Fin 3 => ((y₁ (ν.succAbove i) : ℕ))) =
            (fun i : Fin 3 => ((y₂ (ν.succAbove i) : ℕ))) → y₁ = y₂ := by
        intro y₁ hy₁ y₂ hy₂ heq
        simp only [face, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy₁ hy₂
        have hlt1 : (y₁ ν : ℕ) < m ν := (y₁ ν).2
        have hlt2 : (y₂ ν : ℕ) < m ν := (y₂ ν).2
        ext ρ
        by_cases hρ : ρ = ν
        · subst hρ; omega
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hρ
          exact congrFun heq i
      let emb : { y : BoxSite m // y ∈ face ν } → (Fin 3 → Fin (2 * n)) :=
        fun y i => ⟨(y.1 (ν.succAbove i) : ℕ),
          lt_of_lt_of_le (y.1 (ν.succAbove i)).2 (hm_le (ν.succAbove i))⟩
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        apply Subtype.ext
        refine hinj_face a.1 a.2 b.1 b.2 ?_
        funext i
        exact congrArg (fun f : Fin 3 → Fin (2 * n) => (f i : ℕ)) hab
      have hcard_sub := Fintype.card_le_of_injective emb hemb_inj
      rw [Fintype.card_coe] at hcard_sub
      simpa [Fintype.card_pi] using hcard_sub
    calc
      Bdry.card ≤ (Finset.univ.biUnion face).card := Finset.card_le_card hsub
      _ ≤ ∑ ν : Fin 4, (face ν).card := Finset.card_biUnion_le
      _ ≤ ∑ _ν : Fin 4, (2 * n) ^ 3 := Finset.sum_le_sum fun ν _ => hface_le ν
      _ = 32 * n ^ 3 := by simp; ring
  rw [hsum_def]
  have hbdry_r : (Bdry.card : ℝ) ≤ 32 * (n : ℝ) ^ 3 := by exact_mod_cast hbdry_card
  linarith

/-! ## Section 2: Coordinate-Ordered Spanning Tree and 3-Strip Plaquette Telescoping -/

/-- Canonical coordinate-ordered spanning tree of `BoxSite m` rooted at `0`:
a link `(y, μ)` is a tree link iff `(y ν : ℕ) = 0` for all `ν < μ`. -/
def isBoxTreeLink {m : Fin 4 → ℕ} (e : BoxLink m) : Prop :=
  ∀ ν : Fin 4, ν < e.1.2 → (e.1.1 ν : ℕ) = 0

instance instDecidableIsBoxTreeLink {m : Fin 4 → ℕ} (e : BoxLink m) :
    Decidable (isBoxTreeLink e) := by
  unfold isBoxTreeLink; infer_instance

abbrev BoxTreeLink (m : Fin 4 → ℕ) := { e : BoxLink m // isBoxTreeLink e }
abbrev BoxNonTreeLink (m : Fin 4 → ℕ) := { e : BoxLink m // ¬ isBoxTreeLink e }

def boxRoot (m : Fin 4 → ℕ) (hm : ∀ ν, 1 ≤ m ν) : BoxSite m :=
  fun ν => ⟨0, hm ν⟩

/-- Bijection between `BoxTreeLink m` and non-root vertices `{y : BoxSite m // y ≠ boxRoot m hm}`
sending each tree link `(x, μ)` to its far endpoint `x + e_μ`. -/
def boxTreeEndpointEquiv {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) :
    BoxTreeLink m ≃ { y : BoxSite m // y ≠ boxRoot m hm } where
  toFun e :=
    ⟨boxShift e.1.1.1 e.1.1.2 e.1.2, by
      intro hroot
      have hval := congrArg (fun z : BoxSite m => (z e.1.1.2 : ℕ)) hroot
      rw [boxShift_apply_eq] at hval
      simp [boxRoot] at hval⟩
  invFun y :=
    let S : Finset (Fin 4) := Finset.univ.filter fun ν : Fin 4 => (y.1 ν : ℕ) ≠ 0
    have hS_ne : S.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      apply y.2
      ext ν
      have hnot : ν ∉ S := by rw [h_empty]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simp [boxRoot, hnot]
    let μ : Fin 4 := S.min' hS_ne
    have hμ_mem : μ ∈ S := Finset.min'_mem S hS_ne
    have hyμ_pos : 0 < (y.1 μ : ℕ) :=
      Nat.pos_of_ne_zero (Finset.mem_filter.mp hμ_mem).2
    let x : BoxSite m := Function.update y.1 μ ⟨(y.1 μ : ℕ) - 1, by
      have := (y.1 μ).2; omega⟩
    have hxμ : (x μ : ℕ) + 1 < m μ := by
      have : (x μ : ℕ) = (y.1 μ : ℕ) - 1 := by simp [x]
      have := (y.1 μ).2
      omega
    ⟨⟨(x, μ), hxμ⟩, by
      intro ν hν
      have hnot_S : ν ∉ S := fun h => not_lt_of_ge (Finset.min'_le S ν h) hν
      have hyν : (y.1 ν : ℕ) = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot_S
        exact hnot_S
      have hne : ν ≠ μ := ne_of_lt hν
      simp [x, hne, hyν]⟩
  left_inv e := by
    rcases e with ⟨⟨⟨x, μ⟩, hxμ⟩, htree⟩
    dsimp only at hxμ htree
    apply Subtype.ext; apply Subtype.ext
    dsimp only
    let y := boxShift x μ hxμ
    let S : Finset (Fin 4) := Finset.univ.filter fun ν : Fin 4 => (y ν : ℕ) ≠ 0
    have hμ_in_S : μ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, y, boxShift_apply_eq]
      omega
    have hmin_eq : S.min' ⟨μ, hμ_in_S⟩ = μ := by
      apply le_antisymm
      · exact Finset.min'_le S μ hμ_in_S
      · by_contra hlt
        have hν_lt : S.min' ⟨μ, hμ_in_S⟩ < μ := lt_of_not_ge hlt
        let ν := S.min' ⟨μ, hμ_in_S⟩
        have hν_in : ν ∈ S := Finset.min'_mem S _
        have hyν0 : (y ν : ℕ) = 0 := by
          dsimp only [y]
          rw [boxShift_apply_ne x hxμ (ne_of_lt hν_lt)]
          exact htree ν hν_lt
        exact (Finset.mem_filter.mp hν_in).2 hyν0
    set ν₀ : Fin 4 := S.min' _ with hν₀_def
    have hν₀_eq : ν₀ = μ := hmin_eq
    refine Prod.ext ?_ hν₀_eq
    dsimp only
    refine funext fun ρ => ?_
    by_cases hρ : ρ = ν₀
    · subst hρ
      apply Fin.ext
      rw [Function.update_self]
      change (y ν₀ : ℕ) - 1 = (x ν₀ : ℕ)
      rw [hν₀_eq]
      dsimp only [y]
      rw [boxShift_apply_eq]
      omega
    · rw [Function.update_of_ne hρ]
      have hρμ : ρ ≠ μ := fun h => hρ (h.trans hν₀_eq.symm)
      exact boxShift_apply_ne x hxμ hρμ
  right_inv y := by
    apply Subtype.ext
    dsimp only
    set S : Finset (Fin 4) := Finset.univ.filter fun ν : Fin 4 => (y.1 ν : ℕ) ≠ 0
    have hS_ne : S.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      apply y.2; ext ν
      have hnot : ν ∉ S := by rw [h_empty]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simp [boxRoot, hnot]
    set μ : Fin 4 := S.min' hS_ne
    have hμ_mem : μ ∈ S := Finset.min'_mem S hS_ne
    have hyμ_pos : 0 < (y.1 μ : ℕ) :=
      Nat.pos_of_ne_zero (Finset.mem_filter.mp hμ_mem).2
    refine funext fun ρ => ?_
    by_cases hρ : ρ = μ
    · subst hρ
      apply Fin.ext
      rw [boxShift_apply_eq, Function.update_self]
      change ((y.1 μ : ℕ) - 1) + 1 = (y.1 μ : ℕ)
      omega
    · rw [boxShift_apply_ne _ _ hρ, Function.update_of_ne hρ]

theorem card_boxTreeLink {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) :
    Fintype.card (BoxTreeLink m) + 1 = Fintype.card (BoxSite m) := by
  rw [Fintype.card_congr (boxTreeEndpointEquiv hm)]
  have hsum : Fintype.card { y : BoxSite m // y = boxRoot m hm } +
      Fintype.card { y : BoxSite m // y ≠ boxRoot m hm } =
      Fintype.card (BoxSite m) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun y : BoxSite m => y = boxRoot m hm))
  have hroot1 : Fintype.card { y : BoxSite m // y = boxRoot m hm } = 1 :=
    Fintype.card_unique
  omega

theorem card_boxNonTreeLink_cast {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) :
    (Fintype.card (BoxNonTreeLink m) : ℝ) =
      (Fintype.card (BoxLink m) : ℝ) - (Fintype.card (BoxSite m) : ℝ) + 1 := by
  have hsplit : Fintype.card (BoxTreeLink m) + Fintype.card (BoxNonTreeLink m) =
      Fintype.card (BoxLink m) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (isBoxTreeLink (m := m)))
  have htree := card_boxTreeLink hm
  have hr1 : (Fintype.card (BoxTreeLink m) : ℝ) + (Fintype.card (BoxNonTreeLink m) : ℝ) =
      (Fintype.card (BoxLink m) : ℝ) := by exact_mod_cast hsplit
  have hr2 : (Fintype.card (BoxTreeLink m) : ℝ) + 1 = (Fintype.card (BoxSite m) : ℝ) := by
    exact_mod_cast htree
  linarith

/-- Single-axis plaquette strip stepping coordinate `α < μ` from `0` up to `(y α : ℕ)` while
assuming `(y ν : ℕ) = 0` for all `ν < α` (so both `α`-rails of every plaquette in the strip belong
to `isBoxTreeLink`!). -/
def stripPlaquettes {m : Fin 4 → ℕ} (y : BoxSite m) (α μ : Fin 4)
    (hαμ : α < μ) (hyμ : (y μ : ℕ) + 1 < m μ) :
    ∀ (k : ℕ), k ≤ (y α : ℕ) → List (BoxPlaquette m)
  | 0, _ => []
  | k + 1, hk =>
      let hk_lt : k < m α := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (le_of_lt (y α).2)
      let yk : BoxSite m := Function.update y α ⟨k, hk_lt⟩
      have hyk_α : (yk α : ℕ) + 1 < m α := by
        simp only [yk, Function.update_self]
        exact lt_of_le_of_lt hk (y α).2
      have hyk_μ : (yk μ : ℕ) + 1 < m μ := by
        simp only [yk, Function.update_of_ne (ne_of_gt hαμ)]
        exact hyμ
      ⟨(yk, (α, μ)), ⟨hαμ, hyk_α, hyk_μ⟩⟩ :: stripPlaquettes y α μ hαμ hyμ k (Nat.le_of_succ_le hk)

private theorem stripPlaquettes_length {m : Fin 4 → ℕ} (y : BoxSite m) (α μ : Fin 4)
    (hαμ : α < μ) (hyμ : (y μ : ℕ) + 1 < m μ) (k : ℕ) (hk : k ≤ (y α : ℕ)) :
    (stripPlaquettes y α μ hαμ hyμ k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stripPlaquettes, ih]

private theorem stripPlaquettes_plane {m : Fin 4 → ℕ} (y : BoxSite m) (α μ : Fin 4)
    (hαμ : α < μ) (hyμ : (y μ : ℕ) + 1 < m μ) (k : ℕ) (hk : k ≤ (y α : ℕ)) :
    ∀ p ∈ stripPlaquettes y α μ hαμ hyμ k hk, p.1.2 = (α, μ) ∧ (p.1.1 α : ℕ) < k := by
  induction k with
  | zero => intro p hp; cases hp
  | succ k ih =>
      intro p hp
      simp only [stripPlaquettes, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · simp
      · obtain ⟨hpl, hlt⟩ := ih (Nat.le_of_succ_le hk) p hrest
        exact ⟨hpl, Nat.lt_succ_of_lt hlt⟩

private theorem stripPlaquettes_nodup {m : Fin 4 → ℕ} (y : BoxSite m) (α μ : Fin 4)
    (hαμ : α < μ) (hyμ : (y μ : ℕ) + 1 < m μ) (k : ℕ) (hk : k ≤ (y α : ℕ)) :
    (stripPlaquettes y α μ hαμ hyμ k hk).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
      rw [stripPlaquettes, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih (Nat.le_of_succ_le hk)⟩
      have hlt := (stripPlaquettes_plane y α μ hαμ hyμ k (Nat.le_of_succ_le hk) _ hmem).2
      simp at hlt

private theorem stripPlaquettes_coboundary_sum {m : Fin 4 → ℕ}
    (ξ : BoxLink m → ℝ) (hξ_tree : ∀ e, isBoxTreeLink e → ξ e = 0)
    (y : BoxSite m) (α μ : Fin 4) (hαμ : α < μ) (hyμ : (y μ : ℕ) + 1 < m μ)
    (hy_zero : ∀ ν : Fin 4, ν < α → (y ν : ℕ) = 0)
    (k : ℕ) (hk : k ≤ (y α : ℕ)) :
    let hk_lt : k < m α := lt_of_le_of_lt hk (y α).2
    let h0_lt : 0 < m α := Nat.zero_lt_of_lt hk_lt
    ((stripPlaquettes y α μ hαμ hyμ k hk).map (boxCoboundary m ξ)).sum =
      ξ ⟨(Function.update y α ⟨k, hk_lt⟩, μ), by
          simp [Function.update_of_ne (ne_of_gt hαμ), hyμ]⟩ -
      ξ ⟨(Function.update y α ⟨0, h0_lt⟩, μ), by
          simp [Function.update_of_ne (ne_of_gt hαμ), hyμ]⟩ := by
  induction k with
  | zero => simp [stripPlaquettes]
  | succ k ih =>
      intro hk_lt h0_lt
      simp only [stripPlaquettes, List.map_cons, List.sum_cons]
      rw [ih (Nat.le_of_succ_le hk)]
      unfold boxCoboundary
      let hk'_lt : k < m α := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (le_of_lt (y α).2)
      let yk : BoxSite m := Function.update y α ⟨k, hk'_lt⟩
      have hyk_α : (yk α : ℕ) + 1 < m α := by
        simp only [yk, Function.update_self]; exact lt_of_le_of_lt hk (y α).2
      have hyk_μ : (yk μ : ℕ) + 1 < m μ := by
        simp only [yk, Function.update_of_ne (ne_of_gt hαμ)]; exact hyμ
      let p : BoxPlaquette m := ⟨(yk, (α, μ)), ⟨hαμ, hyk_α, hyk_μ⟩⟩
      have htree1 : isBoxTreeLink (boxPlaquetteLink1 p) := by
        intro ν hν
        dsimp only [boxPlaquetteLink1, p] at hν
        dsimp only [boxPlaquetteLink1, p, yk]
        rw [Function.update_of_ne (ne_of_lt hν)]
        exact hy_zero ν hν
      have htree3 : isBoxTreeLink (boxPlaquetteLink3 p) := by
        intro ν hν
        dsimp only [boxPlaquetteLink3, p] at hν
        dsimp only [boxPlaquetteLink3, p]
        rw [boxShift_apply_ne yk hyk_μ (ne_of_lt (lt_trans hν hαμ))]
        dsimp only [yk]
        rw [Function.update_of_ne (ne_of_lt hν)]
        exact hy_zero ν hν
      have hlink2 : boxPlaquetteLink2 p =
          ⟨(Function.update y α ⟨k + 1, hk_lt⟩, μ), by
            simp [Function.update_of_ne (ne_of_gt hαμ), hyμ]⟩ := by
        refine Subtype.ext (Prod.ext ?_ rfl)
        ext ρ
        by_cases hρα : ρ = α
        · subst hρα; simp [boxPlaquetteLink2, p, boxShift, yk]
        · simp [boxPlaquetteLink2, p, boxShift, yk, hρα]
      have hlink4 : boxPlaquetteLink4 p =
          ⟨(Function.update y α ⟨k, hk'_lt⟩, μ), by
            simp [Function.update_of_ne (ne_of_gt hαμ), hyμ]⟩ := rfl
      change (ξ (boxPlaquetteLink1 p) + ξ (boxPlaquetteLink2 p) -
          ξ (boxPlaquetteLink3 p) - ξ (boxPlaquetteLink4 p)) + _ = _
      rw [hξ_tree _ htree1, hξ_tree _ htree3, hlink2, hlink4]
      ring

private theorem stripPlaquettes_holonomy_prod {N : ℕ} {m : Fin 4 → ℕ}
    (U : BoxLink m → SUN N) (hU_tree : ∀ e, isBoxTreeLink e → U e = 1)
    (y : BoxSite m) (α μ : Fin 4) (hαμ : α < μ) (hyμ : (y μ : ℕ) + 1 < m μ)
    (hy_zero : ∀ ν : Fin 4, ν < α → (y ν : ℕ) = 0)
    (k : ℕ) (hk : k ≤ (y α : ℕ)) :
    let hk_lt : k < m α := lt_of_le_of_lt hk (y α).2
    let h0_lt : 0 < m α := Nat.zero_lt_of_lt hk_lt
    ((stripPlaquettes y α μ hαμ hyμ k hk).map (boxPlaquetteHolonomy m U)).prod =
      U ⟨(Function.update y α ⟨k, hk_lt⟩, μ), by
          simp [Function.update_of_ne (ne_of_gt hαμ), hyμ]⟩ *
      (U ⟨(Function.update y α ⟨0, h0_lt⟩, μ), by
          simp [Function.update_of_ne (ne_of_gt hαμ), hyμ]⟩)⁻¹ := by
  induction k with
  | zero =>
      intro hk_lt h0_lt
      simp [stripPlaquettes]
  | succ k ih =>
      intro hk_lt h0_lt
      simp only [stripPlaquettes, List.map_cons, List.prod_cons]
      rw [ih (Nat.le_of_succ_le hk)]
      unfold boxPlaquetteHolonomy
      let hk'_lt : k < m α := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (le_of_lt (y α).2)
      let yk : BoxSite m := Function.update y α ⟨k, hk'_lt⟩
      have hyk_α : (yk α : ℕ) + 1 < m α := by
        simp only [yk, Function.update_self]; exact lt_of_le_of_lt hk (y α).2
      have hyk_μ : (yk μ : ℕ) + 1 < m μ := by
        simp only [yk, Function.update_of_ne (ne_of_gt hαμ)]; exact hyμ
      let p : BoxPlaquette m := ⟨(yk, (α, μ)), ⟨hαμ, hyk_α, hyk_μ⟩⟩
      have htree1 : isBoxTreeLink (boxPlaquetteLink1 p) := by
        intro ν hν
        dsimp only [boxPlaquetteLink1, p] at hν
        dsimp only [boxPlaquetteLink1, p, yk]
        rw [Function.update_of_ne (ne_of_lt hν)]
        exact hy_zero ν hν
      have htree3 : isBoxTreeLink (boxPlaquetteLink3 p) := by
        intro ν hν
        dsimp only [boxPlaquetteLink3, p] at hν
        dsimp only [boxPlaquetteLink3, p]
        rw [boxShift_apply_ne yk hyk_μ (ne_of_lt (lt_trans hν hαμ))]
        dsimp only [yk]
        rw [Function.update_of_ne (ne_of_lt hν)]
        exact hy_zero ν hν
      have hlink2 : boxPlaquetteLink2 p =
          ⟨(Function.update y α ⟨k + 1, hk_lt⟩, μ), by
            simp [Function.update_of_ne (ne_of_gt hαμ), hyμ]⟩ := by
        refine Subtype.ext (Prod.ext ?_ rfl)
        ext ρ
        by_cases hρα : ρ = α
        · subst hρα; simp [boxPlaquetteLink2, p, boxShift, yk]
        · simp [boxPlaquetteLink2, p, boxShift, yk, hρα]
      have hlink4 : boxPlaquetteLink4 p =
          ⟨(Function.update y α ⟨k, hk'_lt⟩, μ), by
            simp [Function.update_of_ne (ne_of_gt hαμ), hyμ]⟩ := rfl
      change (U (boxPlaquetteLink1 p) * U (boxPlaquetteLink2 p) *
          (U (boxPlaquetteLink3 p))⁻¹ * (U (boxPlaquetteLink4 p))⁻¹) * _ = _
      rw [hU_tree _ htree1, hU_tree _ htree3, hlink2, hlink4]
      group

/-- Full 3-strip plaquette path in `BoxPlaquette m` expressing any link `e : BoxLink m` in terms of
internal plaquettes and tree links! -/
def boxTreePlaquettePath {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) (e : BoxLink m) :
    List (BoxPlaquette m) :=
  let y := e.1.1
  let hyμ := e.2
  if h1 : e.1.2 = 0 then
    []
  else if h2 : e.1.2 = 1 then
    stripPlaquettes y 0 1 (by decide) (h2 ▸ hyμ) (y 0 : ℕ) le_rfl
  else if h3 : e.1.2 = 2 then
    let y0 : BoxSite m := Function.update y 0 ⟨0, hm 0⟩
    have hy0_2 : (y0 2 : ℕ) + 1 < m 2 := by simp [y0]; exact h3 ▸ hyμ
    stripPlaquettes y 0 2 (by decide) (h3 ▸ hyμ) (y 0 : ℕ) le_rfl ++
      stripPlaquettes y0 1 2 (by decide) hy0_2 (y0 1 : ℕ) le_rfl
  else
    have h4 : e.1.2 = 3 := by
      have hn0 : e.1.2.1 ≠ 0 := fun h => h1 (Fin.ext h)
      have hn1 : e.1.2.1 ≠ 1 := fun h => h2 (Fin.ext h)
      have hn2 : e.1.2.1 ≠ 2 := fun h => h3 (Fin.ext h)
      have hlt : e.1.2.1 < 4 := e.1.2.2
      exact Fin.ext (show e.1.2.1 = 3 by omega)
    let y0 : BoxSite m := Function.update y 0 ⟨0, hm 0⟩
    let y01 : BoxSite m := Function.update y0 1 ⟨0, hm 1⟩
    have hy0_3 : (y0 3 : ℕ) + 1 < m 3 := by simp [y0]; exact h4 ▸ hyμ
    have hy01_3 : (y01 3 : ℕ) + 1 < m 3 := by simp [y01, y0]; exact h4 ▸ hyμ
    stripPlaquettes y 0 3 (by decide) (h4 ▸ hyμ) (y 0 : ℕ) le_rfl ++
      stripPlaquettes y0 1 3 (by decide) hy0_3 (y0 1 : ℕ) le_rfl ++
      stripPlaquettes y01 2 3 (by decide) hy01_3 (y01 2 : ℕ) le_rfl

theorem boxTreePlaquettePath_length_le {m : Fin 4 → ℕ} {n : ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n) (e : BoxLink m) :
    (boxTreePlaquettePath hm e).length ≤ 6 * n := by
  unfold boxTreePlaquettePath
  dsimp only
  have h0 : (e.1.1 0 : ℕ) ≤ 2 * n := le_trans (le_of_lt (e.1.1 0).2) (hm_le 0)
  have h1 : (e.1.1 1 : ℕ) ≤ 2 * n := le_trans (le_of_lt (e.1.1 1).2) (hm_le 1)
  have h2 : (e.1.1 2 : ℕ) ≤ 2 * n := le_trans (le_of_lt (e.1.1 2).2) (hm_le 2)
  split_ifs with c0 c1 c2
  · simp
  · rw [stripPlaquettes_length]; omega
  · rw [List.length_append, stripPlaquettes_length, stripPlaquettes_length]
    simp
    omega
  · rw [List.length_append, List.length_append, stripPlaquettes_length,
      stripPlaquettes_length, stripPlaquettes_length]
    simp
    omega

theorem boxTreePlaquettePath_nodup {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) (e : BoxLink m) :
    (boxTreePlaquettePath hm e).Nodup := by
  unfold boxTreePlaquettePath
  dsimp only
  split_ifs with c0 c1 c2
  · exact List.nodup_nil
  · exact stripPlaquettes_nodup _ _ _ _ _ _ _
  · refine List.Nodup.append (stripPlaquettes_nodup _ _ _ _ _ _ _)
      (stripPlaquettes_nodup _ _ _ _ _ _ _) ?_
    intro p hp1 hp2
    have hpl1 := (stripPlaquettes_plane _ _ _ _ _ _ _ p hp1).1
    have hpl2 := (stripPlaquettes_plane _ _ _ _ _ _ _ p hp2).1
    rw [hpl1] at hpl2
    cases hpl2
  · refine List.Nodup.append
      (List.Nodup.append (stripPlaquettes_nodup _ _ _ _ _ _ _)
        (stripPlaquettes_nodup _ _ _ _ _ _ _) ?_)
      (stripPlaquettes_nodup _ _ _ _ _ _ _) ?_
    · intro p hp1 hp2
      have hpl1 := (stripPlaquettes_plane _ _ _ _ _ _ _ p hp1).1
      have hpl2 := (stripPlaquettes_plane _ _ _ _ _ _ _ p hp2).1
      rw [hpl1] at hpl2; cases hpl2
    · intro p hp12 hp3
      have hpl3 := (stripPlaquettes_plane _ _ _ _ _ _ _ p hp3).1
      rcases List.mem_append.mp hp12 with hp1 | hp2
      · have hpl1 := (stripPlaquettes_plane _ _ _ _ _ _ _ p hp1).1
        rw [hpl1] at hpl3; cases hpl3
      · have hpl2 := (stripPlaquettes_plane _ _ _ _ _ _ _ p hp2).1
        rw [hpl2] at hpl3; cases hpl3

theorem boxTreePlaquettePath_coboundary_sum {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (ξ : BoxLink m → ℝ) (hξ_tree : ∀ e, isBoxTreeLink e → ξ e = 0) (e : BoxLink m) :
    ((boxTreePlaquettePath hm e).map (boxCoboundary m ξ)).sum = ξ e := by
  rcases e with ⟨⟨y, μ⟩, hyμ⟩
  dsimp only at hyμ
  unfold boxTreePlaquettePath
  dsimp only
  have hup_self : ∀ (z : BoxSite m) (α : Fin 4),
      Function.update z α ⟨(z α : ℕ), (z α).2⟩ = z := by
    intro z α; ext ρ
    by_cases h : ρ = α
    · subst h; simp
    · simp [h]
  rcases fin4_cases μ with rfl | rfl | rfl | rfl
  · simp only [↓reduceDIte, List.map_nil, List.sum_nil]
    symm; refine hξ_tree _ fun ν hν => (Nat.not_lt_zero ν.1 hν).elim
  · simp only [Fin.reduceEq, ↓reduceDIte]
    rw [stripPlaquettes_coboundary_sum ξ hξ_tree y 0 1 (by decide) hyμ
      (fun ν hν => (Nat.not_lt_zero ν.1 hν).elim) (y 0 : ℕ) le_rfl]
    have ht0 : isBoxTreeLink ⟨(Function.update y 0 ⟨0, hm 0⟩, 1), by simp [hyμ]⟩ := by
      intro ν hν
      dsimp only at hν
      have h0 : ν = 0 := by rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> first | rfl | omega
      subst h0; simp
    rw [hξ_tree _ ht0, sub_zero]
    exact congrArg _ (Subtype.ext (Prod.ext (hup_self y 0) rfl))
  · simp only [Fin.reduceEq, Fin.reduceEq, ↓reduceDIte,
      List.map_append, List.sum_append]
    let y0 : BoxSite m := Function.update y 0 ⟨0, hm 0⟩
    have hy0_2 : (y0 2 : ℕ) + 1 < m 2 := by simp [y0, hyμ]
    rw [stripPlaquettes_coboundary_sum ξ hξ_tree y 0 2 (by decide) hyμ
        (fun ν hν => (Nat.not_lt_zero ν.1 hν).elim) (y 0 : ℕ) le_rfl,
      stripPlaquettes_coboundary_sum ξ hξ_tree y0 1 2 (by decide) hy0_2
        (fun ν hν => by
          have h0 : ν = 0 := by rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst h0; simp [y0]) (y0 1 : ℕ) le_rfl]
    have ht01 : isBoxTreeLink ⟨(Function.update y0 1 ⟨0, hm 1⟩, 2), by simp [y0, hyμ]⟩ := by
      intro ν hν
      dsimp only at hν
      rcases fin4_cases ν with rfl | rfl | rfl | rfl
      · simp [y0]
      · simp
      · omega
      · omega
    rw [hξ_tree _ ht01, sub_zero]
    have hmid : (⟨(Function.update y0 1 ⟨(y0 1 : ℕ), (y0 1).2⟩, 2), by simp [y0, hyμ]⟩ : BoxLink m) =
        ⟨(Function.update y 0 ⟨0, hm 0⟩, 2), by simp [hyμ]⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y0 1) rfl)
    have htop : (⟨(Function.update y 0 ⟨(y 0 : ℕ), (y 0).2⟩, 2), by simp [hyμ]⟩ : BoxLink m) =
        ⟨(y, 2), hyμ⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y 0) rfl)
    rw [hmid, htop]
    ring
  · simp only [Fin.reduceEq, Fin.reduceEq,
      Fin.reduceEq, ↓reduceDIte, List.map_append, List.sum_append]
    let y0 : BoxSite m := Function.update y 0 ⟨0, hm 0⟩
    let y01 : BoxSite m := Function.update y0 1 ⟨0, hm 1⟩
    have hy0_3 : (y0 3 : ℕ) + 1 < m 3 := by simp [y0, hyμ]
    have hy01_3 : (y01 3 : ℕ) + 1 < m 3 := by simp [y01, y0, hyμ]
    rw [stripPlaquettes_coboundary_sum ξ hξ_tree y 0 3 (by decide) hyμ
        (fun ν hν => (Nat.not_lt_zero ν.1 hν).elim) (y 0 : ℕ) le_rfl,
      stripPlaquettes_coboundary_sum ξ hξ_tree y0 1 3 (by decide) hy0_3
        (fun ν hν => by
          have h0 : ν = 0 := by rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst h0; simp [y0]) (y0 1 : ℕ) le_rfl,
      stripPlaquettes_coboundary_sum ξ hξ_tree y01 2 3 (by decide) hy01_3
        (fun ν hν => by
          rcases fin4_cases ν with rfl | rfl | rfl | rfl
          · simp [y01, y0]
          · simp [y01]
          · omega
          · omega) (y01 2 : ℕ) le_rfl]
    have ht012 : isBoxTreeLink ⟨(Function.update y01 2 ⟨0, hm 2⟩, 3), by simp [y01, y0, hyμ]⟩ := by
      intro ν hν
      dsimp only at hν
      rcases fin4_cases ν with rfl | rfl | rfl | rfl
      · simp [y01, y0]
      · simp [y01]
      · simp
      · omega
    rw [hξ_tree _ ht012, sub_zero]
    have hm2 : (⟨(Function.update y01 2 ⟨(y01 2 : ℕ), (y01 2).2⟩, 3), by simp [y01, y0, hyμ]⟩ : BoxLink m) =
        ⟨(Function.update y0 1 ⟨0, hm 1⟩, 3), by simp [y0, hyμ]⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y01 2) rfl)
    have hm1 : (⟨(Function.update y0 1 ⟨(y0 1 : ℕ), (y0 1).2⟩, 3), by simp [y0, hyμ]⟩ : BoxLink m) =
        ⟨(Function.update y 0 ⟨0, hm 0⟩, 3), by simp [hyμ]⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y0 1) rfl)
    have htop : (⟨(Function.update y 0 ⟨(y 0 : ℕ), (y 0).2⟩, 3), by simp [hyμ]⟩ : BoxLink m) =
        ⟨(y, 3), hyμ⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y 0) rfl)
    rw [hm2, hm1, htop]
    ring

theorem boxTreePlaquettePath_holonomy_prod {N : ℕ} {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (U : BoxLink m → SUN N) (hU_tree : ∀ e, isBoxTreeLink e → U e = 1) (e : BoxLink m) :
    ((boxTreePlaquettePath hm e).map (boxPlaquetteHolonomy m U)).prod = U e := by
  rcases e with ⟨⟨y, μ⟩, hyμ⟩
  dsimp only at hyμ
  unfold boxTreePlaquettePath
  dsimp only
  have hup_self : ∀ (z : BoxSite m) (α : Fin 4),
      Function.update z α ⟨(z α : ℕ), (z α).2⟩ = z := by
    intro z α; ext ρ
    by_cases h : ρ = α
    · subst h; simp
    · simp [h]
  rcases fin4_cases μ with rfl | rfl | rfl | rfl
  · simp only [↓reduceDIte, List.map_nil, List.prod_nil]
    symm; refine hU_tree _ fun ν hν => (Nat.not_lt_zero ν.1 hν).elim
  · simp only [Fin.reduceEq, ↓reduceDIte]
    rw [stripPlaquettes_holonomy_prod U hU_tree y 0 1 (by decide) hyμ
      (fun ν hν => (Nat.not_lt_zero ν.1 hν).elim) (y 0 : ℕ) le_rfl]
    have ht0 : isBoxTreeLink ⟨(Function.update y 0 ⟨0, hm 0⟩, 1), by simp [hyμ]⟩ := by
      intro ν hν
      dsimp only at hν
      have h0 : ν = 0 := by rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> first | rfl | omega
      subst h0; simp
    rw [hU_tree _ ht0, inv_one, mul_one]
    exact congrArg _ (Subtype.ext (Prod.ext (hup_self y 0) rfl))
  · simp only [Fin.reduceEq, Fin.reduceEq, ↓reduceDIte,
      List.map_append, List.prod_append]
    let y0 : BoxSite m := Function.update y 0 ⟨0, hm 0⟩
    have hy0_2 : (y0 2 : ℕ) + 1 < m 2 := by simp [y0, hyμ]
    rw [stripPlaquettes_holonomy_prod U hU_tree y 0 2 (by decide) hyμ
        (fun ν hν => (Nat.not_lt_zero ν.1 hν).elim) (y 0 : ℕ) le_rfl,
      stripPlaquettes_holonomy_prod U hU_tree y0 1 2 (by decide) hy0_2
        (fun ν hν => by
          have h0 : ν = 0 := by rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst h0; simp [y0]) (y0 1 : ℕ) le_rfl]
    have ht01 : isBoxTreeLink ⟨(Function.update y0 1 ⟨0, hm 1⟩, 2), by simp [y0, hyμ]⟩ := by
      intro ν hν
      dsimp only at hν
      rcases fin4_cases ν with rfl | rfl | rfl | rfl
      · simp [y0]
      · simp
      · omega
      · omega
    rw [hU_tree _ ht01, inv_one, mul_one]
    have hmid : (⟨(Function.update y0 1 ⟨(y0 1 : ℕ), (y0 1).2⟩, 2), by simp [y0, hyμ]⟩ : BoxLink m) =
        ⟨(Function.update y 0 ⟨0, hm 0⟩, 2), by simp [hyμ]⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y0 1) rfl)
    have htop : (⟨(Function.update y 0 ⟨(y 0 : ℕ), (y 0).2⟩, 2), by simp [hyμ]⟩ : BoxLink m) =
        ⟨(y, 2), hyμ⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y 0) rfl)
    rw [hmid, htop]
    group
  · simp only [Fin.reduceEq, Fin.reduceEq,
      Fin.reduceEq, ↓reduceDIte, List.map_append, List.prod_append]
    let y0 : BoxSite m := Function.update y 0 ⟨0, hm 0⟩
    let y01 : BoxSite m := Function.update y0 1 ⟨0, hm 1⟩
    have hy0_3 : (y0 3 : ℕ) + 1 < m 3 := by simp [y0, hyμ]
    have hy01_3 : (y01 3 : ℕ) + 1 < m 3 := by simp [y01, y0, hyμ]
    rw [stripPlaquettes_holonomy_prod U hU_tree y 0 3 (by decide) hyμ
        (fun ν hν => (Nat.not_lt_zero ν.1 hν).elim) (y 0 : ℕ) le_rfl,
      stripPlaquettes_holonomy_prod U hU_tree y0 1 3 (by decide) hy0_3
        (fun ν hν => by
          have h0 : ν = 0 := by rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst h0; simp [y0]) (y0 1 : ℕ) le_rfl,
      stripPlaquettes_holonomy_prod U hU_tree y01 2 3 (by decide) hy01_3
        (fun ν hν => by
          rcases fin4_cases ν with rfl | rfl | rfl | rfl
          · simp [y01, y0]
          · simp [y01]
          · omega
          · omega) (y01 2 : ℕ) le_rfl]
    have ht012 : isBoxTreeLink ⟨(Function.update y01 2 ⟨0, hm 2⟩, 3), by simp [y01, y0, hyμ]⟩ := by
      intro ν hν
      dsimp only at hν
      rcases fin4_cases ν with rfl | rfl | rfl | rfl
      · simp [y01, y0]
      · simp [y01]
      · simp
      · omega
    rw [hU_tree _ ht012, inv_one, mul_one]
    have hm2 : (⟨(Function.update y01 2 ⟨(y01 2 : ℕ), (y01 2).2⟩, 3), by simp [y01, y0, hyμ]⟩ : BoxLink m) =
        ⟨(Function.update y0 1 ⟨0, hm 1⟩, 3), by simp [y0, hyμ]⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y01 2) rfl)
    have hm1 : (⟨(Function.update y0 1 ⟨(y0 1 : ℕ), (y0 1).2⟩, 3), by simp [y0, hyμ]⟩ : BoxLink m) =
        ⟨(Function.update y 0 ⟨0, hm 0⟩, 3), by simp [hyμ]⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y0 1) rfl)
    have htop : (⟨(Function.update y 0 ⟨(y 0 : ℕ), (y 0).2⟩, 3), by simp [hyμ]⟩ : BoxLink m) =
        ⟨(y, 3), hyμ⟩ := by
      exact Subtype.ext (Prod.ext (hup_self y 0) rfl)
    rw [hm2, hm1, htop]
    group

private theorem list_sum_map_le_finset_sum_of_nodup {α : Type*} [Fintype α] [DecidableEq α]
    {L : List α} (hL : L.Nodup) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (L.map f).sum ≤ ∑ a : α, f a := by
  rw [← List.sum_toFinset f hL]
  exact Finset.sum_le_univ_sum_of_nonneg hf

private theorem list_sum_sq_le_length_mul_sum_sq :
    ∀ (L : List ℝ), (L.sum) ^ 2 ≤ (L.length : ℝ) * (L.map fun x => x ^ 2).sum
  | [] => by simp
  | a :: tl => by
      simp only [List.sum_cons, List.length_cons, List.map_cons]
      by_cases h0 : tl.length = 0
      · have hnil : tl = [] := List.eq_nil_of_length_eq_zero h0
        subst hnil; simp
      · have hpos : (0 : ℝ) < (tl.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have ih := list_sum_sq_le_length_mul_sum_sq tl
        -- (a + S)² ≤ (k + 1) a² + ((k + 1)/k) S² because k a² - 2 a S + S²/k = (√k a - S/√k)² ≥ 0!
        have hcs : (a + tl.sum) ^ 2 ≤
            ((tl.length : ℝ) + 1) * a ^ 2 +
              (((tl.length : ℝ) + 1) / (tl.length : ℝ)) * (tl.sum) ^ 2 := by
          have h1 : 0 ≤ ((tl.length : ℝ) * a - tl.sum) ^ 2 := sq_nonneg _
          have h2 : (a + tl.sum) ^ 2 * (tl.length : ℝ) ≤
              (((tl.length : ℝ) + 1) * a ^ 2) * (tl.length : ℝ) +
                ((tl.length : ℝ) + 1) * (tl.sum) ^ 2 := by
            nlinarith
          have h3 : (a + tl.sum) ^ 2 * (tl.length : ℝ) ≤
              (((tl.length : ℝ) + 1) * a ^ 2 +
                (((tl.length : ℝ) + 1) / (tl.length : ℝ)) * (tl.sum) ^ 2) * (tl.length : ℝ) := by
            have hsimp : (((tl.length : ℝ) + 1) / (tl.length : ℝ)) * (tl.sum) ^ 2 * (tl.length : ℝ) =
                ((tl.length : ℝ) + 1) * (tl.sum) ^ 2 := by
              field_simp [ne_of_gt hpos]
            linarith
          exact le_of_mul_le_mul_right h3 hpos
        have hmul : (((tl.length : ℝ) + 1) / (tl.length : ℝ)) * (tl.sum) ^ 2 ≤
            ((tl.length : ℝ) + 1) * (tl.map fun x => x ^ 2).sum := by
          calc
            (((tl.length : ℝ) + 1) / (tl.length : ℝ)) * (tl.sum) ^ 2
                ≤ (((tl.length : ℝ) + 1) / (tl.length : ℝ)) *
                  ((tl.length : ℝ) * (tl.map fun x => x ^ 2).sum) :=
                  mul_le_mul_of_nonneg_left ih (by positivity)
            _ = ((tl.length : ℝ) + 1) * (tl.map fun x => x ^ 2).sum := by
                  field_simp [ne_of_gt hpos]
        push_cast
        linarith

/-- **3-Strip Real Tree-Gauge Poincaré Inequality**:
For every `ξ : BoxLink m → ℝ` vanishing on `isBoxTreeLink` and every `e : BoxLink m`,
`(ξ e)² ≤ (6 * n) * ∑ p : BoxPlaquette m, (boxCoboundary m ξ p)²`. -/
theorem boxNonTree_coord_sq_le {m : Fin 4 → ℕ} {n : ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    (ξ : BoxLink m → ℝ) (hξ_tree : ∀ e, isBoxTreeLink e → ξ e = 0) (e : BoxLink m) :
    (ξ e) ^ 2 ≤ (6 * (n : ℝ)) * ∑ p : BoxPlaquette m, (boxCoboundary m ξ p) ^ 2 := by
  classical
  let L := boxTreePlaquettePath hm e
  rw [← boxTreePlaquettePath_coboundary_sum hm ξ hξ_tree e]
  have h1 := list_sum_sq_le_length_mul_sum_sq (L.map (boxCoboundary m ξ))
  rw [List.length_map, List.map_map] at h1
  have hlen : (L.length : ℝ) ≤ 6 * (n : ℝ) := by
    exact_mod_cast boxTreePlaquettePath_length_le hm hm_le e
  have hnodup := list_sum_map_le_finset_sum_of_nodup (boxTreePlaquettePath_nodup hm e)
    (fun p => sq_nonneg (boxCoboundary m ξ p))
  have hsum_nn : 0 ≤ (L.map (fun p => (boxCoboundary m ξ p) ^ 2)).sum := by
    have : 0 ≤ ((L.map (boxCoboundary m ξ)).length : ℝ) := Nat.cast_nonneg _
    exact List.sum_nonneg (by
      intro x hx; rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact sq_nonneg _)
  calc
    ((L.map (boxCoboundary m ξ)).sum) ^ 2
        ≤ (L.length : ℝ) * (L.map (fun p => (boxCoboundary m ξ p) ^ 2)).sum := h1
    _ ≤ (6 * (n : ℝ)) * ∑ p : BoxPlaquette m, (boxCoboundary m ξ p) ^ 2 :=
          mul_le_mul hlen hnodup hsum_nn (by positivity)

/-- **3-Strip Unitary `SU(N)` Tree-Gauge Holonomy Bound**:
For every `U : BoxLink m → SUN N` equal to `1` on `isBoxTreeLink` and every `e : BoxLink m`,
`hsNormSq (1 - U e) ≤ (6 * n) * ∑ p : BoxPlaquette m, hsNormSq (1 - boxPlaquetteHolonomy m U p)`. -/
theorem boxNonTree_unitary_hsNormSq_le {N : ℕ} {m : Fin 4 → ℕ} {n : ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    {hs_list_le : ∀ (W : List (Matrix (Fin N) (Fin N) ℂ)),
      (∀ M ∈ W, M ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      TruthMines.Core.LinearAlgebra.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - W.prod) ≤
        (W.length : ℝ) * (W.map fun M =>
          TruthMines.Core.LinearAlgebra.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - M)).sum}
    (U : BoxLink m → SUN N) (hU_tree : ∀ e, isBoxTreeLink e → U e = 1) (e : BoxLink m) :
    TruthMines.Core.LinearAlgebra.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - (U e : Matrix (Fin N) (Fin N) ℂ)) ≤
      (6 * (n : ℝ)) * ∑ p : BoxPlaquette m,
        TruthMines.Core.LinearAlgebra.hsNormSq
          ((1 : Matrix (Fin N) (Fin N) ℂ) - (boxPlaquetteHolonomy m U p : Matrix (Fin N) (Fin N) ℂ)) := by
  classical
  let L := boxTreePlaquettePath hm e
  let W : List (Matrix (Fin N) (Fin N) ℂ) :=
    L.map fun p => ((boxPlaquetteHolonomy m U p : SUN N) : Matrix (Fin N) (Fin N) ℂ)
  have hcoe_prod : ∀ l : List (SUN N),
      ((l.prod : SUN N) : Matrix (Fin N) (Fin N) ℂ) =
        (l.map fun g : SUN N => (g : Matrix (Fin N) (Fin N) ℂ)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons g tl ih =>
        simp only [List.prod_cons, List.map_cons]
        rw [← ih]
        rfl
  have hprod_eq : W.prod = ((U e : SUN N) : Matrix (Fin N) (Fin N) ℂ) := by
    have h1 := congrArg (fun g : SUN N => (g : Matrix (Fin N) (Fin N) ℂ))
      (boxTreePlaquettePath_holonomy_prod hm U hU_tree e)
    rw [← h1, hcoe_prod, List.map_map]
    rfl
  rw [← hprod_eq]
  have hW_unit : ∀ M ∈ W, M ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    intro M hM
    rcases List.mem_map.mp hM with ⟨p, _, rfl⟩
    exact (Matrix.mem_specialUnitaryGroup_iff.mp (boxPlaquetteHolonomy m U p).2).1
  have h1 := hs_list_le W hW_unit
  rw [List.length_map, List.map_map] at h1
  have hlen : (L.length : ℝ) ≤ 6 * (n : ℝ) := by
    exact_mod_cast boxTreePlaquettePath_length_le hm hm_le e
  have hnodup := list_sum_map_le_finset_sum_of_nodup (boxTreePlaquettePath_nodup hm e)
    (fun p => TruthMines.Core.LinearAlgebra.hsNormSq_nonneg
      ((1 : Matrix (Fin N) (Fin N) ℂ) - (boxPlaquetteHolonomy m U p : Matrix (Fin N) (Fin N) ℂ)))
  have hsum_nn : 0 ≤ (L.map fun p => TruthMines.Core.LinearAlgebra.hsNormSq
      ((1 : Matrix (Fin N) (Fin N) ℂ) - (boxPlaquetteHolonomy m U p : Matrix (Fin N) (Fin N) ℂ))).sum :=
    List.sum_nonneg (by
      intro x hx; rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      exact TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _)
  calc
    TruthMines.Core.LinearAlgebra.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - W.prod)
        ≤ (L.length : ℝ) * (L.map fun p => TruthMines.Core.LinearAlgebra.hsNormSq
            ((1 : Matrix (Fin N) (Fin N) ℂ) -
              (boxPlaquetteHolonomy m U p : Matrix (Fin N) (Fin N) ℂ))).sum := h1
    _ ≤ (6 * (n : ℝ)) * ∑ p : BoxPlaquette m, TruthMines.Core.LinearAlgebra.hsNormSq
          ((1 : Matrix (Fin N) (Fin N) ℂ) -
            (boxPlaquetteHolonomy m U p : Matrix (Fin N) (Fin N) ℂ)) :=
          mul_le_mul hlen hnodup hsum_nn (by positivity)

/-! ## Section 3: Exact Surjectivity of `d_B` from Non-Tree Links and Finite-Tile Orthogonal Projection -/

/-- Extends a non-tree link cochain `ξ : BoxNonTreeLink m → ℝ` by `0` on `isBoxTreeLink`. -/
def extendNonTree (m : Fin 4 → ℕ) (ξ : BoxNonTreeLink m → ℝ) (e : BoxLink m) : ℝ :=
  if h : isBoxTreeLink e then 0 else ξ ⟨e, h⟩

theorem extendNonTree_tree {m : Fin 4 → ℕ} (ξ : BoxNonTreeLink m → ℝ)
    {e : BoxLink m} (he : isBoxTreeLink e) :
    extendNonTree m ξ e = 0 := by
  simp [extendNonTree, he]

theorem extendNonTree_nonTree {m : Fin 4 → ℕ} (ξ : BoxNonTreeLink m → ℝ)
    (e : BoxNonTreeLink m) :
    extendNonTree m ξ e.1 = ξ e := by
  simp [extendNonTree, e.2]

/-- Every `w = boxCoboundary m η` in `im(d_B)` equals `boxCoboundary m (extendNonTree m ξ)` for some
non-tree cochain `ξ : BoxNonTreeLink m → ℝ` (subtracting the root-to-site tree potential of `η`). -/
theorem exists_nonTree_coboundary_eq {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (η : BoxLink m → ℝ) :
    ∃ ξ : BoxNonTreeLink m → ℝ,
      boxCoboundary m (extendNonTree m ξ) = boxCoboundary m η := by
  let segSum : Fin 4 → BoxSite m → ℕ → ℝ := fun α z k =>
    ∑ j ∈ Finset.range k,
      if hj : j + 1 < m α then
        η ⟨(Function.update z α ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩, α),
          by simp [hj]⟩
      else 0
  let f : BoxSite m → ℝ := fun y =>
    let y0 : BoxSite m := Function.update y 0 ⟨0, hm 0⟩
    let y01 : BoxSite m := Function.update y0 1 ⟨0, hm 1⟩
    let y012 : BoxSite m := Function.update y01 2 ⟨0, hm 2⟩
    segSum 3 y012 (y 3 : ℕ) + segSum 2 y01 (y 2 : ℕ) +
      segSum 1 y0 (y 1 : ℕ) + segSum 0 y (y 0 : ℕ)
  have hseg_succ : ∀ (α : Fin 4) (z : BoxSite m) (k : ℕ) (hk1 : k + 1 < m α),
      segSum α z (k + 1) - segSum α z k =
        η ⟨(Function.update z α ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk1⟩, α),
          by simp [hk1]⟩ := by
    intro α z k hk1
    dsimp only [segSum]
    rw [Finset.sum_range_succ]
    simp only [hk1, ↓reduceDIte]
    ring
  have hseg_congr : ∀ (α : Fin 4) (z₁ z₂ : BoxSite m) (k : ℕ),
      (∀ ν ≠ α, z₁ ν = z₂ ν) → segSum α z₁ k = segSum α z₂ k := by
    intro α z₁ z₂ k h_eq
    dsimp only [segSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · have hupd : Function.update z₁ α ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ =
          Function.update z₂ α ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ := by
        refine funext fun ν => ?_
        by_cases hν : ν = α
        · subst hν; simp
        · simp [hν, h_eq ν hν]
      congr 1; apply Subtype.ext; exact Prod.ext hupd rfl
    · rfl
  have hdf_tree : ∀ (e : BoxLink m), isBoxTreeLink e →
      f (boxShift e.1.1 e.1.2 e.2) - f e.1.1 = η e := by
    rintro ⟨⟨y, μ⟩, hyμ⟩ htree
    dsimp only at hyμ
    unfold isBoxTreeLink at htree
    dsimp only at htree
    have hup_self : ∀ (z : BoxSite m) (α : Fin 4),
        Function.update z α ⟨(z α : ℕ), (z α).2⟩ = z := by
      intro z α; refine funext fun ρ => ?_
      by_cases h : ρ = α
      · subst h; simp
      · simp [h]
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · let y' : BoxSite m := boxShift y 0 hyμ
      change f y' - f y = η ⟨(y, 0), hyμ⟩
      have hy'0 : Function.update y' 0 ⟨0, hm 0⟩ = Function.update y 0 ⟨0, hm 0⟩ := by
        refine funext fun ν => ?_
        by_cases h : ν = 0 <;> simp [h, y', boxShift]
      have h1 : y' 1 = y 1 := boxShift_apply_ne y hyμ (by decide)
      have h2 : y' 2 = y 2 := boxShift_apply_ne y hyμ (by decide)
      have h3 : y' 3 = y 3 := boxShift_apply_ne y hyμ (by decide)
      dsimp only [f]
      simp only [hy'0, h1, h2, h3]
      have hs0 : segSum 0 y' (y' 0 : ℕ) = segSum 0 y ((y 0 : ℕ) + 1) := by
        rw [hseg_congr 0 y' y (y' 0 : ℕ) (fun ν hν => boxShift_apply_ne y hyμ hν)]
        dsimp only [y']
        rw [boxShift_apply_eq]
      rw [hs0]
      have hdiff := hseg_succ 0 y (y 0 : ℕ) hyμ
      have hlink : (⟨(Function.update y 0 ⟨(y 0 : ℕ), (y 0).2⟩, 0), by simp [hyμ]⟩ : BoxLink m) =
          ⟨(y, 0), hyμ⟩ := Subtype.ext (Prod.ext (hup_self y 0) rfl)
      rw [hlink] at hdiff
      linarith
    · have hy0_zero : (y 0 : ℕ) = 0 := htree 0 (by decide)
      let y' : BoxSite m := boxShift y 1 hyμ
      change f y' - f y = η ⟨(y, 1), hyμ⟩
      have hy'0_zero : (y' 0 : ℕ) = 0 := by
        dsimp only [y']; rw [boxShift_apply_ne y hyμ (by decide)]; exact hy0_zero
      have hy_eq_y0 : Function.update y 0 ⟨0, hm 0⟩ = y := by
        refine funext fun ν => ?_
        by_cases h : ν = 0
        · subst h; apply Fin.ext; simpa using hy0_zero.symm
        · simp [h]
      have hy'10 : Function.update (Function.update y' 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩ =
          Function.update (Function.update y 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩ := by
        refine funext fun ν => ?_
        rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp [y', boxShift]
      have h2 : y' 2 = y 2 := boxShift_apply_ne y hyμ (by decide)
      have h3 : y' 3 = y 3 := boxShift_apply_ne y hyμ (by decide)
      dsimp only [f]
      have hs0_y : segSum 0 y (y 0 : ℕ) = 0 := by simp [segSum, hy0_zero]
      have hs0_y' : segSum 0 y' (y' 0 : ℕ) = 0 := by simp [segSum, hy'0_zero]
      rw [hs0_y, hs0_y', add_zero, add_zero]
      simp only [hy'10, h2, h3]
      have hs1 : segSum 1 (Function.update y' 0 ⟨0, hm 0⟩) (y' 1 : ℕ) =
          segSum 1 y ((y 1 : ℕ) + 1) := by
        rw [hseg_congr 1 (Function.update y' 0 ⟨0, hm 0⟩) y (y' 1 : ℕ) (fun ν hν => by
          by_cases h0 : ν = 0
          · subst h0; apply Fin.ext; simpa using hy0_zero.symm
          · simp [h0, y', boxShift, hν])]
        dsimp only [y']; rw [boxShift_apply_eq]
      rw [hs1, hy_eq_y0]
      have hdiff := hseg_succ 1 y (y 1 : ℕ) hyμ
      have hlink : (⟨(Function.update y 1 ⟨(y 1 : ℕ), (y 1).2⟩, 1), by simp [hyμ]⟩ : BoxLink m) =
          ⟨(y, 1), hyμ⟩ := Subtype.ext (Prod.ext (hup_self y 1) rfl)
      rw [hlink] at hdiff
      linarith
    · have hy0_zero : (y 0 : ℕ) = 0 := htree 0 (by decide)
      have hy1_zero : (y 1 : ℕ) = 0 := htree 1 (by decide)
      let y' : BoxSite m := boxShift y 2 hyμ
      change f y' - f y = η ⟨(y, 2), hyμ⟩
      have hy'0_zero : (y' 0 : ℕ) = 0 := by
        dsimp only [y']; rw [boxShift_apply_ne y hyμ (by decide)]; exact hy0_zero
      have hy'1_zero : (y' 1 : ℕ) = 0 := by
        dsimp only [y']; rw [boxShift_apply_ne y hyμ (by decide)]; exact hy1_zero
      have hy01_eq_y : Function.update (Function.update y 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩ = y := by
        refine funext fun ν => ?_
        rcases fin4_cases ν with rfl | rfl | rfl | rfl
        · apply Fin.ext; simpa using hy0_zero.symm
        · apply Fin.ext; simpa using hy1_zero.symm
        · simp
        · simp
      have hy'012 : Function.update (Function.update (Function.update y' 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩) 2 ⟨0, hm 2⟩ =
          Function.update (Function.update (Function.update y 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩) 2 ⟨0, hm 2⟩ := by
        refine funext fun ν => ?_
        rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp [y', boxShift]
      have h3 : y' 3 = y 3 := boxShift_apply_ne y hyμ (by decide)
      dsimp only [f]
      have hs0_y : segSum 0 y (y 0 : ℕ) = 0 := by simp [segSum, hy0_zero]
      have hs0_y' : segSum 0 y' (y' 0 : ℕ) = 0 := by simp [segSum, hy'0_zero]
      have hs1_y : segSum 1 (Function.update y 0 ⟨0, hm 0⟩) (y 1 : ℕ) = 0 := by simp [segSum, hy1_zero]
      have hs1_y' : segSum 1 (Function.update y' 0 ⟨0, hm 0⟩) (y' 1 : ℕ) = 0 := by simp [segSum, hy'1_zero]
      rw [hs0_y, hs0_y', hs1_y, hs1_y', add_zero, add_zero, add_zero, add_zero]
      simp only [hy'012, h3]
      have hs2 : segSum 2 (Function.update (Function.update y' 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩) (y' 2 : ℕ) =
          segSum 2 y ((y 2 : ℕ) + 1) := by
        rw [hseg_congr 2 (Function.update (Function.update y' 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩) y (y' 2 : ℕ)
          (fun ν hν => by
            rcases fin4_cases ν with rfl | rfl | rfl | rfl
            · apply Fin.ext; simpa using hy0_zero.symm
            · apply Fin.ext; simpa using hy1_zero.symm
            · exact (hν rfl).elim
            · simp [y', boxShift])]
        dsimp only [y']; rw [boxShift_apply_eq]
      rw [hs2, hy01_eq_y]
      have hdiff := hseg_succ 2 y (y 2 : ℕ) hyμ
      have hlink : (⟨(Function.update y 2 ⟨(y 2 : ℕ), (y 2).2⟩, 2), by simp [hyμ]⟩ : BoxLink m) =
          ⟨(y, 2), hyμ⟩ := Subtype.ext (Prod.ext (hup_self y 2) rfl)
      rw [hlink] at hdiff
      linarith
    · have hy0_zero : (y 0 : ℕ) = 0 := htree 0 (by decide)
      have hy1_zero : (y 1 : ℕ) = 0 := htree 1 (by decide)
      have hy2_zero : (y 2 : ℕ) = 0 := htree 2 (by decide)
      let y' : BoxSite m := boxShift y 3 hyμ
      change f y' - f y = η ⟨(y, 3), hyμ⟩
      have hy'0_zero : (y' 0 : ℕ) = 0 := by
        dsimp only [y']; rw [boxShift_apply_ne y hyμ (by decide)]; exact hy0_zero
      have hy'1_zero : (y' 1 : ℕ) = 0 := by
        dsimp only [y']; rw [boxShift_apply_ne y hyμ (by decide)]; exact hy1_zero
      have hy'2_zero : (y' 2 : ℕ) = 0 := by
        dsimp only [y']; rw [boxShift_apply_ne y hyμ (by decide)]; exact hy2_zero
      have hy012_eq_y :
          Function.update (Function.update (Function.update y 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩) 2 ⟨0, hm 2⟩ = y := by
        refine funext fun ν => ?_
        rcases fin4_cases ν with rfl | rfl | rfl | rfl
        · apply Fin.ext; simpa using hy0_zero.symm
        · apply Fin.ext; simpa using hy1_zero.symm
        · apply Fin.ext; simpa using hy2_zero.symm
        · simp
      dsimp only [f]
      have hs0_y : segSum 0 y (y 0 : ℕ) = 0 := by simp [segSum, hy0_zero]
      have hs0_y' : segSum 0 y' (y' 0 : ℕ) = 0 := by simp [segSum, hy'0_zero]
      have hs1_y : segSum 1 (Function.update y 0 ⟨0, hm 0⟩) (y 1 : ℕ) = 0 := by simp [segSum, hy1_zero]
      have hs1_y' : segSum 1 (Function.update y' 0 ⟨0, hm 0⟩) (y' 1 : ℕ) = 0 := by simp [segSum, hy'1_zero]
      have hs2_y : segSum 2 (Function.update (Function.update y 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩) (y 2 : ℕ) = 0 := by
        simp [segSum, hy2_zero]
      have hs2_y' : segSum 2 (Function.update (Function.update y' 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩) (y' 2 : ℕ) = 0 := by
        simp [segSum, hy'2_zero]
      rw [hs0_y, hs0_y', hs1_y, hs1_y', hs2_y, hs2_y',
        add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
      have hs3 : segSum 3
          (Function.update (Function.update (Function.update y' 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩) 2 ⟨0, hm 2⟩)
          (y' 3 : ℕ) = segSum 3 y ((y 3 : ℕ) + 1) := by
        rw [hseg_congr 3
          (Function.update (Function.update (Function.update y' 0 ⟨0, hm 0⟩) 1 ⟨0, hm 1⟩) 2 ⟨0, hm 2⟩)
          y (y' 3 : ℕ) (fun ν hν => by
            rcases fin4_cases ν with rfl | rfl | rfl | rfl
            · apply Fin.ext; simpa using hy0_zero.symm
            · apply Fin.ext; simpa using hy1_zero.symm
            · apply Fin.ext; simpa using hy2_zero.symm
            · exact (hν rfl).elim)]
        dsimp only [y']; rw [boxShift_apply_eq]
      rw [hs3, hy012_eq_y]
      have hdiff := hseg_succ 3 y (y 3 : ℕ) hyμ
      have hlink : (⟨(Function.update y 3 ⟨(y 3 : ℕ), (y 3).2⟩, 3), by simp [hyμ]⟩ : BoxLink m) =
          ⟨(y, 3), hyμ⟩ := Subtype.ext (Prod.ext (hup_self y 3) rfl)
      rw [hlink] at hdiff
      exact hdiff
  let ξ : BoxNonTreeLink m → ℝ := fun e =>
    η e.1 - (f (boxShift e.1.1.1 e.1.1.2 e.1.2) - f e.1.1.1)
  refine ⟨ξ, ?_⟩
  have hrel : ∀ e : BoxLink m,
      extendNonTree m ξ e = η e - (f (boxShift e.1.1 e.1.2 e.2) - f e.1.1) := by
    intro e
    unfold extendNonTree
    split_ifs with he
    · rw [hdf_tree e he, sub_self]
    · rfl
  funext p
  unfold boxCoboundary
  rw [hrel, hrel, hrel, hrel]
  dsimp only [boxPlaquetteLink1, boxPlaquetteLink2, boxPlaquetteLink3, boxPlaquetteLink4]
  have hcomm := boxShift_comm p.1.1 (ne_of_lt p.2.1) p.2.2.1 p.2.2.2
  dsimp only at hcomm
  rw [hcomm]
  ring

/-- Abstract finite-dimensional orthonormal range basis construction on `(P → ℝ)` (parameterized by
abstract `[Fintype P] [Fintype ι]` so `EuclideanSpace` never unfolds concrete box subtypes). -/
theorem exists_im_orthonormalBasis_of_injective {P ι : Type*} [Fintype P] [Fintype ι]
    (d : (ι → ℝ) →ₗ[ℝ] (P → ℝ)) (hd : Function.Injective d) :
    ∃ (u : Fin (Fintype.card ι) → P → ℝ)
      (Ψ : (Fin (Fintype.card ι) → ℝ) ≃ₗ[ℝ] (ι → ℝ)),
      (∀ j k, (∑ p : P, u j p * u k p) = if j = k then 1 else 0) ∧
      (∀ (z : Fin (Fintype.card ι) → ℝ) (p : P),
        d (Ψ z) p = ∑ k : Fin (Fintype.card ι), z k * u k p) := by
  let toE : (P → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ P := (EuclideanSpace.equiv P ℝ).symm.toLinearEquiv
  let dE : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ P := toE.toLinearMap.comp d
  have hdE : Function.Injective dE := toE.injective.comp hd
  have hrank : Module.finrank ℝ (LinearMap.range dE) = Fintype.card ι := by
    rw [← (LinearEquiv.ofInjective dE hdE).finrank_eq, Module.finrank_pi]
  let bW : OrthonormalBasis (Fin (Fintype.card ι)) ℝ (LinearMap.range dE) :=
    (stdOrthonormalBasis ℝ (LinearMap.range dE)).reindex (finCongr hrank)
  let u : Fin (Fintype.card ι) → P → ℝ := fun k => ((bW k : EuclideanSpace ℝ P)).ofLp
  let Ψ : (Fin (Fintype.card ι) → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    (((EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ).symm.toLinearEquiv).trans
      bW.repr.symm.toLinearEquiv).trans (LinearEquiv.ofInjective dE hdE).symm
  refine ⟨u, Ψ, ?_, ?_⟩
  · intro j k
    have horth := bW.orthonormal
    rw [orthonormal_iff_ite] at horth
    have h := horth j k
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    simpa [u, mul_comm] using h
  · intro z p
    let zE : EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
      (EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ).symm z
    have h1 : dE (Ψ z) = (bW.repr.symm zE : EuclideanSpace ℝ P) := by
      dsimp only [Ψ]
      simp only [LinearEquiv.trans_apply]
      exact congrArg Subtype.val ((LinearEquiv.ofInjective dE hdE).apply_symm_apply (bW.repr.symm zE))
    have h2 : d (Ψ z) p = ((bW.repr.symm zE : EuclideanSpace ℝ P)).ofLp p :=
      congrArg (fun v : EuclideanSpace ℝ P => v.ofLp p) h1
    have hsum := bW.sum_repr (bW.repr.symm zE)
    rw [bW.repr.apply_symm_apply] at hsum
    rw [h2, ← hsum, AddSubmonoidClass.coe_finsetSum]
    have hcoe : ∀ i, (((zE.ofLp i • bW i : LinearMap.range dE) : EuclideanSpace ℝ P)).ofLp p =
        z i * u i p := fun _ => rfl
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hcoe i

/-- Linear map `d_{B, nonTree} : (BoxNonTreeLink m → ℝ) →ₗ[ℝ] (BoxPlaquette m → ℝ)`. -/
def boxNonTreeCoboundaryLM (m : Fin 4 → ℕ) :
    (BoxNonTreeLink m → ℝ) →ₗ[ℝ] (BoxPlaquette m → ℝ) where
  toFun ξ := boxCoboundary m (extendNonTree m ξ)
  map_add' ξ₁ ξ₂ := by
    funext p
    have hadd : ∀ e : BoxLink m,
        extendNonTree m (ξ₁ + ξ₂) e = extendNonTree m ξ₁ e + extendNonTree m ξ₂ e := by
      intro e; unfold extendNonTree; split_ifs with he <;> simp
    unfold boxCoboundary; simp only [hadd, Pi.add_apply]; ring
  map_smul' c ξ := by
    funext p
    have hsmul : ∀ e : BoxLink m,
        extendNonTree m (c • ξ) e = c * extendNonTree m ξ e := by
      intro e; unfold extendNonTree; split_ifs with he <;> simp
    unfold boxCoboundary; simp only [hsmul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem boxNonTreeCoboundaryLM_injective {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) :
    Function.Injective (boxNonTreeCoboundaryLM m) := by
  intro ξ₁ ξ₂ heq
  let δ := ξ₁ - ξ₂
  have h0 : boxCoboundary m (extendNonTree m δ) = 0 := by
    change boxNonTreeCoboundaryLM m δ = 0
    rw [map_sub, sub_eq_zero.mpr heq]
  have hn : ∃ n : ℕ, ∀ ν, m ν ≤ 2 * n :=
    ⟨∑ ν : Fin 4, m ν, fun ν =>
      le_trans (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ν))
        (by omega)⟩
  rcases hn with ⟨n, hm_le⟩
  ext e
  have hsq := boxNonTree_coord_sq_le hm hm_le (extendNonTree m δ)
    (fun e' he' => extendNonTree_tree δ he') e.1
  rw [h0] at hsq
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, extendNonTree_nonTree] at hsq
  have hd0 : δ e = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp hd0

/-- Plaquette-indexed coordinates of the `k`-th orthonormal basis vector of `im(d_B)`. -/
noncomputable def boxImBasisVec {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) :
    Fin (Fintype.card (BoxNonTreeLink m)) → BoxPlaquette m → ℝ :=
  (exists_im_orthonormalBasis_of_injective (boxNonTreeCoboundaryLM m)
    (boxNonTreeCoboundaryLM_injective hm)).choose

/-- Linear isomorphism `Ψ_W : (Fin |BoxNonTreeLink m| → ℝ) ≃ₗ[ℝ] (BoxNonTreeLink m → ℝ)` mapping
standard orthonormal coordinates `z` on `im(d_B)` to non-tree link coordinates `ξ` so that
`boxCoboundary m (extendNonTree m (Ψ_W z)) p = ∑ k, z k * boxImBasisVec hm k p`. -/
noncomputable def boxOrthonormalToNonTreeEquiv {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) :
    (Fin (Fintype.card (BoxNonTreeLink m)) → ℝ) ≃ₗ[ℝ] (BoxNonTreeLink m → ℝ) :=
  (exists_im_orthonormalBasis_of_injective (boxNonTreeCoboundaryLM m)
    (boxNonTreeCoboundaryLM_injective hm)).choose_spec.choose

theorem boxImBasisVec_orthonormal {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (j k : Fin (Fintype.card (BoxNonTreeLink m))) :
    (∑ p : BoxPlaquette m, boxImBasisVec hm j p * boxImBasisVec hm k p) =
      if j = k then 1 else 0 :=
  (exists_im_orthonormalBasis_of_injective (boxNonTreeCoboundaryLM m)
    (boxNonTreeCoboundaryLM_injective hm)).choose_spec.choose_spec.1 j k

theorem boxCoboundary_boxOrthonormalToNonTreeEquiv {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (z : Fin (Fintype.card (BoxNonTreeLink m)) → ℝ) (p : BoxPlaquette m) :
    boxCoboundary m (extendNonTree m (boxOrthonormalToNonTreeEquiv hm z)) p =
      ∑ k : Fin (Fintype.card (BoxNonTreeLink m)), z k * boxImBasisVec hm k p :=
  (exists_im_orthonormalBasis_of_injective (boxNonTreeCoboundaryLM m)
    (boxNonTreeCoboundaryLM_injective hm)).choose_spec.choose_spec.2 z p

/-- Orthogonal projection `P_B : (BoxPlaquette m → ℝ) → (BoxPlaquette m → ℝ)` onto `im(d_B)`. -/
noncomputable def boxMaxwellProj {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (v : BoxPlaquette m → ℝ) (p : BoxPlaquette m) : ℝ :=
  ∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
    (∑ q : BoxPlaquette m, boxImBasisVec hm k q * v q) * boxImBasisVec hm k p

theorem boxMaxwellProj_symm {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (u v : BoxPlaquette m → ℝ) :
    (∑ p : BoxPlaquette m, u p * boxMaxwellProj hm v p) =
      ∑ p : BoxPlaquette m, boxMaxwellProj hm u p * v p := by
  unfold boxMaxwellProj
  have hl_pull : (∑ p : BoxPlaquette m, u p *
      ∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
        (∑ q : BoxPlaquette m, boxImBasisVec hm k q * v q) * boxImBasisVec hm k p) =
      ∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
        (∑ x : BoxPlaquette m, boxImBasisVec hm k x * u x) *
          (∑ q : BoxPlaquette m, boxImBasisVec hm k q * v q) := by
    trans (∑ p : BoxPlaquette m, ∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
        u p * ((∑ q : BoxPlaquette m, boxImBasisVec hm k q * v q) * boxImBasisVec hm k p))
    · exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
  have hr_pull : (∑ p : BoxPlaquette m,
      (∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
        (∑ q : BoxPlaquette m, boxImBasisVec hm k q * u q) * boxImBasisVec hm k p) * v p) =
      ∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
        (∑ x : BoxPlaquette m, boxImBasisVec hm k x * u x) *
          (∑ q : BoxPlaquette m, boxImBasisVec hm k q * v q) := by
    trans (∑ p : BoxPlaquette m, ∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
        ((∑ q : BoxPlaquette m, boxImBasisVec hm k q * u q) * boxImBasisVec hm k p) * v p)
    · exact Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
  rw [hl_pull, hr_pull]

theorem boxMaxwellProj_idem {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (v : BoxPlaquette m → ℝ) :
    boxMaxwellProj hm (boxMaxwellProj hm v) = boxMaxwellProj hm v := by
  funext p
  unfold boxMaxwellProj
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h1 : (∑ q : BoxPlaquette m, boxImBasisVec hm k q *
      ∑ j : Fin (Fintype.card (BoxNonTreeLink m)),
        (∑ r : BoxPlaquette m, boxImBasisVec hm j r * v r) * boxImBasisVec hm j q) =
      ∑ j : Fin (Fintype.card (BoxNonTreeLink m)),
        (∑ r : BoxPlaquette m, boxImBasisVec hm j r * v r) *
          (∑ q : BoxPlaquette m, boxImBasisVec hm j q * boxImBasisVec hm k q) := by
    trans (∑ q : BoxPlaquette m, ∑ j : Fin (Fintype.card (BoxNonTreeLink m)),
        boxImBasisVec hm k q * ((∑ r : BoxPlaquette m, boxImBasisVec hm j r * v r) *
          boxImBasisVec hm j q))
    · exact Finset.sum_congr rfl fun q _ => Finset.mul_sum _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
  rw [h1]
  simp_rw [boxImBasisVec_orthonormal hm]
  simp

theorem boxMaxwellProj_eq_self_of_coboundary {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (η : BoxLink m → ℝ) :
    boxMaxwellProj hm (boxCoboundary m η) = boxCoboundary m η := by
  obtain ⟨ξ, hξ⟩ := exists_nonTree_coboundary_eq hm η
  rw [← hξ]
  let z := (boxOrthonormalToNonTreeEquiv hm).symm ξ
  have hξ_eq : ξ = boxOrthonormalToNonTreeEquiv hm z :=
    ((boxOrthonormalToNonTreeEquiv hm).apply_symm_apply ξ).symm
  rw [hξ_eq]
  funext p
  rw [boxCoboundary_boxOrthonormalToNonTreeEquiv hm z p]
  unfold boxMaxwellProj
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp_rw [boxCoboundary_boxOrthonormalToNonTreeEquiv hm z]
  have h1 : (∑ q : BoxPlaquette m, boxImBasisVec hm k q *
      ∑ j : Fin (Fintype.card (BoxNonTreeLink m)), z j * boxImBasisVec hm j q) =
      ∑ j : Fin (Fintype.card (BoxNonTreeLink m)),
        z j * (∑ q : BoxPlaquette m, boxImBasisVec hm j q * boxImBasisVec hm k q) := by
    trans (∑ q : BoxPlaquette m, ∑ j : Fin (Fintype.card (BoxNonTreeLink m)),
        boxImBasisVec hm k q * (z j * boxImBasisVec hm j q))
    · exact Finset.sum_congr rfl fun q _ => Finset.mul_sum _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
  rw [h1]
  simp_rw [boxImBasisVec_orthonormal hm]
  simp

def genericDelta {P : Type*} [DecidableEq P] (p : P) (q : P) : ℝ :=
  if q = p then 1 else 0

private theorem sum_mul_genericDelta {P : Type*} [Fintype P] [DecidableEq P]
    (g : P → ℝ) (p : P) :
    (∑ q : P, g q * genericDelta p q) = g p := by
  simp [genericDelta]

private theorem sum_genericDelta_mul {P : Type*} [Fintype P] [DecidableEq P]
    (p : P) (g : P → ℝ) :
    (∑ q : P, genericDelta p q * g q) = g p := by
  simp [genericDelta]

private theorem generic_orthonormal_row_sq_le_one {P : Type*} [Fintype P] [DecidableEq P]
    {K : ℕ} (u : Fin K → P → ℝ)
    (horth : ∀ j k : Fin K, (∑ p : P, u j p * u k p) = if j = k then 1 else 0)
    (p : P) :
    (∑ k : Fin K, (u k p) ^ 2) ≤ 1 := by
  let proj : P → ℝ := fun q => ∑ k : Fin K, u k p * u k q
  have hproj_sq : (∑ q : P, (proj q) ^ 2) = ∑ k : Fin K, (u k p) ^ 2 := by
    dsimp only [proj]
    have hexp : ∀ q : P, (∑ k : Fin K, u k p * u k q) ^ 2 =
        ∑ j : Fin K, ∑ k : Fin K, (u j p * u k p) * (u j q * u k q) := by
      intro q
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, horth]
    simp [sq]
  have hrem_nn : 0 ≤ ∑ q : P, (genericDelta p q - proj q) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpyth : (∑ q : P, (genericDelta p q - proj q) ^ 2) =
      1 - ∑ k : Fin K, (u k p) ^ 2 := by
    have hexp : ∀ q : P, (genericDelta p q - proj q) ^ 2 =
        (genericDelta p q) ^ 2 - 2 * (genericDelta p q * proj q) + (proj q) ^ 2 :=
      fun _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_genericDelta_mul, hproj_sq]
    have hdsq : (∑ q : P, (genericDelta p q) ^ 2) = 1 := by simp [genericDelta]
    have hproj_p : proj p = ∑ k : Fin K, (u k p) ^ 2 :=
      Finset.sum_congr rfl fun k _ => (sq (u k p)).symm
    rw [hdsq, hproj_p]
    ring
  linarith

/-- Standard delta basis vector `e_p` on `BoxPlaquette m`. -/
def boxPlaqDelta {m : Fin 4 → ℕ} (p : BoxPlaquette m) : BoxPlaquette m → ℝ :=
  genericDelta p

theorem boxMaxwellProj_entry {m : Fin 4 → ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (p q : BoxPlaquette m) :
    boxMaxwellProj hm (boxPlaqDelta q) p =
      ∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
        boxImBasisVec hm k q * boxImBasisVec hm k p := by
  unfold boxMaxwellProj boxPlaqDelta
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_mul_genericDelta]

theorem boxMaxwellProj_diag_le_one {m : Fin 4 → ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (p : BoxPlaquette m) :
    (∑ k : Fin (Fintype.card (BoxNonTreeLink m)), (boxImBasisVec hm k p) ^ 2) ≤ 1 :=
  generic_orthonormal_row_sq_le_one (boxImBasisVec hm) (boxImBasisVec_orthonormal hm) p

theorem boxMaxwellProj_trace {m : Fin 4 → ℕ}
    (hm : ∀ ν, 1 ≤ m ν) :
    (∑ p : BoxPlaquette m, boxMaxwellProj hm (boxPlaqDelta p) p) =
      (Fintype.card (BoxNonTreeLink m) : ℝ) := by
  simp_rw [boxMaxwellProj_entry, ← sq]
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin (Fintype.card (BoxNonTreeLink m)),
      (∑ p : BoxPlaquette m, (boxImBasisVec hm k p) ^ 2) = 1 := by
    intro k
    simpa [sq] using boxImBasisVec_orthonormal hm k k
  simp [h1]

/-! ## Section 4: Infinite-Volume 4D Lattice Maxwell Fourier Operator on `BoxPlaquette m` -/

/-- Normalized 1D Brillouin-zone probability measure `(2π)⁻¹ dx` on `[-π, π]`. -/
noncomputable def bzMeasure1D : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Icc (-Real.pi) Real.pi)

instance instIsProbabilityMeasureBZ1D : IsProbabilityMeasure bzMeasure1D := by
  constructor
  unfold bzMeasure1D
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    show Real.pi - -Real.pi = 2 * Real.pi by ring,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
    inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), ENNReal.ofReal_one]

/-- Product 4D and 3D Brillouin-zone probability measures. -/
noncomputable def bzMeasure4D : Measure (Fin 4 → ℝ) :=
  Measure.pi (fun _ : Fin 4 => bzMeasure1D)

noncomputable def bzMeasure3D : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 => bzMeasure1D)

instance instIsProbabilityMeasureBZ4D : IsProbabilityMeasure bzMeasure4D := by
  unfold bzMeasure4D; infer_instance

instance instIsProbabilityMeasureBZ3D : IsProbabilityMeasure bzMeasure3D := by
  unfold bzMeasure3D; infer_instance

private theorem integral_bzMeasure1D_eq_intervalIntegral {g : ℝ → ℝ} :
    ∫ θ, g θ ∂bzMeasure1D = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g θ := by
  unfold bzMeasure1D
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

private theorem integral_bzMeasure1D_cos_int (r : ℤ) :
    ∫ θ, Real.cos ((r : ℝ) * θ) ∂bzMeasure1D = if r = 0 then 1 else 0 := by
  have hc : Continuous (fun θ : ℝ => Real.cos ((r : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [integral_bzMeasure1D_eq_intervalIntegral]
  by_cases hr : r = 0
  · subst hr
    simp
    field_simp [ne_of_gt Real.pi_pos]
    ring
  · simp only [hr, ↓reduceIte]
    have hr_ne : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Real.sin ((r : ℝ) * t) / (r : ℝ))
          (Real.cos ((r : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (r : ℝ) * t) (r : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (r : ℝ)
      have h2 := (h1.sin).div_const (r : ℝ)
      exact h2.congr_deriv (by field_simp [hr_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
    have h1 : Real.sin ((r : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi r
    have h2 : Real.sin ((r : ℝ) * (-Real.pi)) = 0 := by
      have : (r : ℝ) * (-Real.pi) = ((-r : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [this]; exact Real.sin_int_mul_pi (-r)
    rw [h1, h2]; simp

private theorem integral_bzMeasure1D_sin_int (r : ℤ) :
    ∫ θ, Real.sin ((r : ℝ) * θ) ∂bzMeasure1D = 0 := by
  have hc : Continuous (fun θ : ℝ => Real.sin ((r : ℝ) * θ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [integral_bzMeasure1D_eq_intervalIntegral]
  by_cases hr : r = 0
  · subst hr; simp
  · have hr_ne : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => -Real.cos ((r : ℝ) * t) / (r : ℝ))
          (Real.sin ((r : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (r : ℝ) * t) (r : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (r : ℝ)
      have h2 := (h1.cos).neg.div_const (r : ℝ)
      exact h2.congr_deriv (by field_simp [hr_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
    have heven : Real.cos ((r : ℝ) * (-Real.pi)) = Real.cos ((r : ℝ) * Real.pi) := by
      rw [mul_neg, Real.cos_neg]
    rw [heven]; simp

private theorem integrable_of_bounded_meas {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

private theorem integral_bzMeasurePi_cos_intDot :
    ∀ (d : ℕ) (r : Fin d → ℤ),
      ∫ k, Real.cos (∑ α : Fin d, (r α : ℝ) * k α)
        ∂(Measure.pi (fun _ : Fin d => bzMeasure1D)) =
        if r = 0 then 1 else 0
  | 0, r => by
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      simp
  | d + 1, r => by
      let μd := Measure.pi (fun _ : Fin d => bzMeasure1D)
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => bzMeasure1D) 0
      let g : ℝ × (Fin d → ℝ) → ℝ := fun z =>
        Real.cos ((r 0 : ℝ) * z.1 + ∑ j : Fin d, (r (Fin.succ j) : ℝ) * z.2 j)
      have hcomp : (fun k : Fin (d + 1) → ℝ =>
          Real.cos (∑ α : Fin (d + 1), (r α : ℝ) * k α)) =
          g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0) := by
        funext k
        dsimp only [g, Function.comp_apply]
        rw [Fin.sum_univ_succ]
        rfl
      have hg_meas : Measurable g := by
        refine Real.continuous_cos.measurable.comp ?_
        refine ((measurable_const.mul measurable_fst).add ?_)
        exact Finset.measurable_sum _ fun j _ =>
          measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)
      rw [hcomp]
      refine Eq.trans (hmp.integral_comp' g) ?_
      · have hg_int : Integrable g (bzMeasure1D.prod μd) :=
          integrable_of_bounded_meas hg_meas (fun z => Real.abs_cos_le_one _)
        rw [integral_prod g hg_int]
        have hinner : ∀ θ : ℝ,
            (∫ k' : Fin d → ℝ, g (θ, k') ∂μd) =
              Real.cos ((r 0 : ℝ) * θ) *
                (if (fun j : Fin d => r (Fin.succ j)) = 0 then 1 else 0) -
              Real.sin ((r 0 : ℝ) * θ) *
                ∫ k' : Fin d → ℝ,
                  Real.sin (∑ j : Fin d, (r (Fin.succ j) : ℝ) * k' j) ∂μd := by
          intro θ
          have hexp : (fun k' : Fin d → ℝ => g (θ, k')) =
              fun k' => Real.cos ((r 0 : ℝ) * θ) *
                  Real.cos (∑ j : Fin d, (r (Fin.succ j) : ℝ) * k' j) -
                Real.sin ((r 0 : ℝ) * θ) *
                  Real.sin (∑ j : Fin d, (r (Fin.succ j) : ℝ) * k' j) := by
            funext k'; dsimp only [g]; exact Real.cos_add _ _
          have hc_int : Integrable
              (fun k' : Fin d → ℝ => Real.cos (∑ j : Fin d, (r (Fin.succ j) : ℝ) * k' j)) μd :=
            integrable_of_bounded_meas
              (Real.continuous_cos.measurable.comp
                (Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)))
              (fun _ => Real.abs_cos_le_one _)
          have hs_int : Integrable
              (fun k' : Fin d → ℝ => Real.sin (∑ j : Fin d, (r (Fin.succ j) : ℝ) * k' j)) μd :=
            integrable_of_bounded_meas
              (Real.continuous_sin.measurable.comp
                (Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)))
              (fun _ => Real.abs_sin_le_one _)
          rw [hexp, integral_sub (hc_int.const_mul _) (hs_int.const_mul _),
            integral_const_mul, integral_const_mul,
            integral_bzMeasurePi_cos_intDot d (fun j => r (Fin.succ j))]
        simp_rw [hinner]
        have hc1 : Integrable (fun θ : ℝ => Real.cos ((r 0 : ℝ) * θ)) bzMeasure1D :=
          integrable_of_bounded_meas
            (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))
            (fun _ => Real.abs_cos_le_one _)
        have hs1 : Integrable (fun θ : ℝ => Real.sin ((r 0 : ℝ) * θ)) bzMeasure1D :=
          integrable_of_bounded_meas
            (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))
            (fun _ => Real.abs_sin_le_one _)
        rw [integral_sub (hc1.mul_const _) (hs1.mul_const _),
          integral_mul_const, integral_mul_const,
          integral_bzMeasure1D_cos_int (r 0), integral_bzMeasure1D_sin_int (r 0),
          zero_mul, sub_zero]
        by_cases hr0 : r 0 = 0
        · simp only [hr0, ↓reduceIte, one_mul]
          by_cases hrs : (fun j : Fin d => r (Fin.succ j)) = 0
          · have hr_all : r = 0 := by
              ext α; refine Fin.cases hr0 (fun j => congrFun hrs j) α
            have h1 : (if (fun j : Fin d => r (Fin.succ j)) = 0 then (1 : ℝ) else 0) = 1 := ite_eq_left_of_eq_true _ _ (eq_true hrs)
            have h2 : (if r = 0 then (1 : ℝ) else 0) = 1 := ite_eq_left_of_eq_true _ _ (eq_true hr_all)
            linarith
          · have hr_ne : r ≠ 0 := fun hr_all =>
              hrs (by ext j; exact congrFun hr_all (Fin.succ j))
            simp only [hrs, hr_ne, ↓reduceIte]
        · have hr_ne : r ≠ 0 := fun hr_all => hr0 (congrFun hr_all 0)
          simp only [hr0, hr_ne, ↓reduceIte, zero_mul]

private theorem bzMeasure3D_eq :
    bzMeasure3D =
      ENNReal.ofReal (((2 * Real.pi) ^ (3 : ℕ))⁻¹) •
        (volume : Measure (Fin 3 → ℝ)).restrict
          (Set.Icc (fun _ : Fin 3 => -Real.pi) (fun _ : Fin 3 => Real.pi)) := by
  unfold bzMeasure3D
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have hIcc : Set.Icc (fun _ : Fin 3 => -Real.pi) (fun _ : Fin 3 => Real.pi) =
      Set.univ.pi (fun _ : Fin 3 => Set.Icc (-Real.pi) Real.pi) := by
    ext p
    simp only [Set.mem_Icc, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [hIcc, MeasureTheory.volume_pi, Measure.restrict_pi_pi, Measure.pi_pi]
  have hpow : ENNReal.ofReal (((2 * Real.pi) ^ (3 : ℕ))⁻¹) =
      ∏ _i : Fin 3, ENNReal.ofReal ((2 * Real.pi)⁻¹) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹), inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [bzMeasure1D, smul_eq_mul]

private theorem integral_bzMeasure3D_freeMaxwellIntegrand (r : ℕ) :
    ∫ p, freeMaxwellIntegrand r p ∂bzMeasure3D = freeMaxwellAxialPropagator r := by
  rw [bzMeasure3D_eq, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ (3 : ℕ))⁻¹),
    smul_eq_mul]
  rfl

/-- Partial trigonometric sum `1 + 2 ∑_{j=1}^M q^j cos(j θ)` of the 1D Poisson kernel. -/
private noncomputable def poissonPartial (q : ℝ) (M : ℕ) (θ : ℝ) : ℝ :=
  1 + 2 * ∑ j ∈ Finset.range M, q ^ (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * θ)

private theorem poissonPartial_mul_denom (q : ℝ) :
    ∀ (M : ℕ) (θ : ℝ),
      poissonPartial q M θ * (1 - 2 * q * Real.cos θ + q ^ 2) =
        (1 - q ^ 2) -
          2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) +
          2 * q ^ (M + 2) * Real.cos ((M : ℝ) * θ)
  | 0, θ => by
      simp [poissonPartial]
      ring
  | M + 1, θ => by
      have ih := poissonPartial_mul_denom q M θ
      have hstep : poissonPartial q (M + 1) θ =
          poissonPartial q M θ + 2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) := by
        unfold poissonPartial
        rw [Finset.sum_range_succ]
        ring
      have htrig : 2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) * Real.cos θ =
          Real.cos (((M + 2 : ℕ) : ℝ) * θ) + Real.cos ((M : ℝ) * θ) := by
        have h1 := Real.cos_add (((M + 1 : ℕ) : ℝ) * θ) θ
        have h2 := Real.cos_sub (((M + 1 : ℕ) : ℝ) * θ) θ
        have ha : ((M + 1 : ℕ) : ℝ) * θ + θ = ((M + 2 : ℕ) : ℝ) * θ := by push_cast; ring
        have hb : ((M + 1 : ℕ) : ℝ) * θ - θ = (M : ℝ) * θ := by push_cast; ring
        rw [ha] at h1; rw [hb] at h2
        linarith
      rw [hstep, add_mul, ih]
      have hmid : (2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ)) *
          (1 - 2 * q * Real.cos θ + q ^ 2) =
          2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) -
            2 * q ^ (M + 2) * (2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) * Real.cos θ) +
            2 * q ^ (M + 3) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) := by
        ring
      rw [hmid, htrig]
      have hc2 : ((M + 1 + 1 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hc2]
      ring

private theorem integral_bzMeasure1D_cos_mul_poissonPartial (q : ℝ) {r M : ℕ} (hrM : r ≤ M) :
    ∫ θ, Real.cos ((r : ℝ) * θ) * poissonPartial q M θ ∂bzMeasure1D = q ^ r := by
  have hexp : (fun θ : ℝ => Real.cos ((r : ℝ) * θ) * poissonPartial q M θ) =
      fun θ : ℝ => Real.cos ((((r : ℤ) : ℝ)) * θ) +
        ∑ j ∈ Finset.range M,
          q ^ (j + 1) *
            (Real.cos ((((r : ℤ) + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ) +
             Real.cos ((((r : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) := by
    funext θ
    unfold poissonPartial
    have hdist : Real.cos ((r : ℝ) * θ) *
        (1 + 2 * ∑ j ∈ Finset.range M, q ^ (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * θ)) =
        Real.cos ((((r : ℤ) : ℝ)) * θ) +
          ∑ j ∈ Finset.range M,
            q ^ (j + 1) * (2 * Real.cos ((r : ℝ) * θ) * Real.cos (((j + 1 : ℕ) : ℝ) * θ)) := by
      push_cast
      rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdist]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 := Real.cos_add ((r : ℝ) * θ) (((j + 1 : ℕ) : ℝ) * θ)
    have h2 := Real.cos_sub ((r : ℝ) * θ) (((j + 1 : ℕ) : ℝ) * θ)
    have ha : (r : ℝ) * θ + ((j + 1 : ℕ) : ℝ) * θ =
        ((((r : ℤ) + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * θ := by push_cast; ring
    have hb : (r : ℝ) * θ - ((j + 1 : ℕ) : ℝ) * θ =
        ((((r : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * θ := by push_cast; ring
    rw [ha] at h1; rw [hb] at h2
    linarith
  rw [hexp]
  have hc0 : Integrable (fun θ : ℝ => Real.cos ((((r : ℤ) : ℝ)) * θ)) bzMeasure1D :=
    integrable_of_bounded_meas
      (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))
      (fun _ => Real.abs_cos_le_one _)
  have hsum_int : ∀ j ∈ Finset.range M,
      Integrable (fun θ : ℝ =>
        q ^ (j + 1) *
          (Real.cos ((((r : ℤ) + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ) +
           Real.cos ((((r : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ))) bzMeasure1D := by
    intro j _
    refine (integrable_of_bounded_meas ?_ (C := 2) (fun θ => ?_)).const_mul _
    · exact (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)).add
        (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))
    · linarith [abs_add_le (Real.cos ((((r : ℤ) + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ))
          (Real.cos ((((r : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)),
        Real.abs_cos_le_one ((((r : ℤ) + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ),
        Real.abs_cos_le_one ((((r : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)]
  rw [integral_add hc0 (integrable_finsetSum _ hsum_int),
    integral_bzMeasure1D_cos_int (r : ℤ), integral_finsetSum _ hsum_int]
  have hterm : ∀ j ∈ Finset.range M,
      (∫ θ, q ^ (j + 1) *
        (Real.cos ((((r : ℤ) + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ) +
         Real.cos ((((r : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) ∂bzMeasure1D) =
      if r = j + 1 then q ^ (j + 1) else 0 := by
    intro j _
    have hca : Integrable
        (fun θ : ℝ => Real.cos ((((r : ℤ) + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) bzMeasure1D :=
      integrable_of_bounded_meas
        (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))
        (fun _ => Real.abs_cos_le_one _)
    have hcb : Integrable
        (fun θ : ℝ => Real.cos ((((r : ℤ) - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) bzMeasure1D :=
      integrable_of_bounded_meas
        (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))
        (fun _ => Real.abs_cos_le_one _)
    rw [integral_const_mul, integral_add hca hcb,
      integral_bzMeasure1D_cos_int, integral_bzMeasure1D_cos_int]
    have hne_pos : ((r : ℤ) + ((j + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    simp only [hne_pos, ↓reduceIte, zero_add]
    by_cases hsub : (r : ℤ) - ((j + 1 : ℕ) : ℤ) = 0
    · have hrj : r = j + 1 := by omega
      simp only [hsub, ↓reduceIte, mul_one]
      simp only [hrj, ↓reduceIte]
    · have hrj : r ≠ j + 1 := by omega
      simp only [hsub, hrj, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · have hr0 : ((r : ℤ)) ≠ 0 := by omega
    simp only [hr0, ↓reduceIte, zero_add]
    have hmem : r - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (r - 1)]
    · have h1 : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
      simp [h1]
    · intro j _ hj
      have hne : r ≠ j + 1 := by omega
      simp [hne]
    · intro hnot; exact (hnot hmem).elim

private theorem integral_bzMeasure1D_poisson_cos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (r : ℕ) :
    ∫ θ, Real.cos ((r : ℝ) * θ) / (1 - 2 * q * Real.cos θ + q ^ 2) ∂bzMeasure1D =
      q ^ r / (1 - q ^ 2) := by
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1mq2_pos : 0 < 1 - q ^ 2 := by nlinarith
  have hden_ge : ∀ θ : ℝ, (1 - q) ^ 2 ≤ 1 - 2 * q * Real.cos θ + q ^ 2 := by
    intro θ
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    nlinarith
  have hden_pos : ∀ θ : ℝ, 0 < 1 - 2 * q * Real.cos θ + q ^ 2 :=
    fun θ => lt_of_lt_of_le (sq_pos_of_pos h1mq_pos) (hden_ge θ)
  set I : ℝ := ∫ θ, Real.cos ((r : ℝ) * θ) / (1 - 2 * q * Real.cos θ + q ^ 2) ∂bzMeasure1D
  have hI_int : Integrable
      (fun θ : ℝ => Real.cos ((r : ℝ) * θ) / (1 - 2 * q * Real.cos θ + q ^ 2)) bzMeasure1D := by
    refine integrable_of_bounded_meas ?_ (C := 1 / (1 - q) ^ 2) (fun θ => ?_)
    · exact (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)).div
        ((measurable_const.sub ((measurable_const.mul Real.continuous_cos.measurable))).add
          measurable_const)
    · rw [abs_div, abs_of_pos (hden_pos θ)]
      exact div_le_div₀ (by norm_num) (Real.abs_cos_le_one _) (sq_pos_of_pos h1mq_pos) (hden_ge θ)
  have hbound : ∀ k : ℕ,
      |q ^ r - (1 - q ^ 2) * I| ≤ (4 * q ^ (r + k + 1)) / (1 - q) ^ 2 := by
    intro k
    let M := r + k
    have hrM : r ≤ M := Nat.le_add_right r k
    let rem : ℝ → ℝ := fun θ =>
      Real.cos ((r : ℝ) * θ) *
        (-2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) +
          2 * q ^ (M + 2) * Real.cos ((M : ℝ) * θ)) /
        (1 - 2 * q * Real.cos θ + q ^ 2)
    have hpt : ∀ θ : ℝ,
        Real.cos ((r : ℝ) * θ) * poissonPartial q M θ -
          (1 - q ^ 2) * (Real.cos ((r : ℝ) * θ) / (1 - 2 * q * Real.cos θ + q ^ 2)) =
          rem θ := by
      intro θ
      have hne : 1 - 2 * q * Real.cos θ + q ^ 2 ≠ 0 := ne_of_gt (hden_pos θ)
      have hid := poissonPartial_mul_denom q M θ
      have hmul :
          (Real.cos ((r : ℝ) * θ) * poissonPartial q M θ -
            (1 - q ^ 2) * (Real.cos ((r : ℝ) * θ) / (1 - 2 * q * Real.cos θ + q ^ 2))) *
            (1 - 2 * q * Real.cos θ + q ^ 2) =
          rem θ * (1 - 2 * q * Real.cos θ + q ^ 2) := by
        dsimp only [rem]
        rw [div_mul_cancel₀ _ hne, sub_mul, mul_assoc (1 - q ^ 2), div_mul_cancel₀ _ hne,
          mul_assoc, hid]
        ring
      exact mul_right_cancel₀ hne hmul
    have hrem_abs : ∀ θ : ℝ, |rem θ| ≤ (4 * q ^ (M + 1)) / (1 - q) ^ 2 := by
      intro θ
      dsimp only [rem]
      rw [abs_div, abs_mul, abs_of_pos (hden_pos θ)]
      have hqM_nn : 0 ≤ q ^ (M + 1) := pow_nonneg hq0 _
      have hqM2_le : q ^ (M + 2) ≤ q ^ (M + 1) := by
        rw [pow_succ]
        exact mul_le_of_le_one_right hqM_nn (le_of_lt hq1)
      have hnum : |Real.cos ((r : ℝ) * θ)| *
          |-2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) +
            2 * q ^ (M + 2) * Real.cos ((M : ℝ) * θ)| ≤ 4 * q ^ (M + 1) := by
        have h1 : |-2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) +
            2 * q ^ (M + 2) * Real.cos ((M : ℝ) * θ)| ≤
            2 * q ^ (M + 1) + 2 * q ^ (M + 2) := by
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · have heq1 : |-2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ)| =
                (2 * q ^ (M + 1)) * |Real.cos (((M + 1 : ℕ) : ℝ) * θ)| := by
              rw [show -2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) =
                -(2 * q ^ (M + 1) * Real.cos (((M + 1 : ℕ) : ℝ) * θ)) by ring,
                abs_neg, abs_mul, abs_of_nonneg (by positivity)]
            rw [heq1]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
          · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q ^ (M + 2))]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        have h2 : 2 * q ^ (M + 1) + 2 * q ^ (M + 2) ≤ 4 * q ^ (M + 1) := by linarith
        calc
          |Real.cos ((r : ℝ) * θ)| * _
              ≤ 1 * (4 * q ^ (M + 1)) :=
                mul_le_mul (Real.abs_cos_le_one _) (le_trans h1 h2) (abs_nonneg _) zero_le_one
          _ = 4 * q ^ (M + 1) := one_mul _
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1mq_pos) (hden_ge θ)
    have hp_int : Integrable
        (fun θ : ℝ => Real.cos ((r : ℝ) * θ) * poissonPartial q M θ) bzMeasure1D := by
      have hcont : Continuous (fun θ : ℝ => Real.cos ((r : ℝ) * θ) * poissonPartial q M θ) := by
        unfold poissonPartial
        refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul ?_
        refine continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_))
        exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      exact integrable_of_bounded_meas hcont.measurable
        (C := 1 + 2 * ∑ j ∈ Finset.range M, |q ^ (j + 1)|)
        (fun θ => by
          rw [abs_mul]
          calc
            |Real.cos ((r : ℝ) * θ)| * |poissonPartial q M θ|
                ≤ 1 * |poissonPartial q M θ| :=
                  mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |poissonPartial q M θ| := one_mul _
            _ ≤ 1 + 2 * ∑ j ∈ Finset.range M, |q ^ (j + 1)| := by
                  unfold poissonPartial
                  refine le_trans (abs_add_le _ _) ?_
                  rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
                  rw [abs_mul]
                  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have hdiff_eq : q ^ r - (1 - q ^ 2) * I = ∫ θ, rem θ ∂bzMeasure1D := by
      rw [← integral_bzMeasure1D_cos_mul_poissonPartial q hrM]
      dsimp only [I]
      rw [← integral_const_mul, ← integral_sub hp_int (hI_int.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall hpt)
    rw [hdiff_eq]
    calc
      |∫ θ, rem θ ∂bzMeasure1D|
          = ‖∫ θ, rem θ ∂bzMeasure1D‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ, ‖rem θ‖ ∂bzMeasure1D := norm_integral_le_integral_norm rem
      _ ≤ ∫ _θ, (4 * q ^ (M + 1)) / (1 - q) ^ 2 ∂bzMeasure1D := by
            refine integral_mono ?_ (integrable_const _) (fun θ => by
              rw [Real.norm_eq_abs]; exact hrem_abs θ)
            exact ((hp_int.sub (hI_int.const_mul _)).congr (Eventually.of_forall hpt)).norm
      _ = (4 * q ^ (r + k + 1)) / (1 - q) ^ 2 := by simp [M]
  have htend : Tendsto (fun k : ℕ => (4 * q ^ (r + k + 1)) / (1 - q) ^ 2) atTop (𝓝 0) := by
    have hp0 : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have hp1 : Tendsto (fun k : ℕ => (4 * q ^ (r + 1) / (1 - q) ^ 2) * q ^ k) atTop (𝓝 0) := by
      simpa using hp0.const_mul (4 * q ^ (r + 1) / (1 - q) ^ 2)
    refine hp1.congr fun k => ?_
    have : r + k + 1 = (r + 1) + k := by omega
    rw [this, pow_add]
    ring
  have hzero : |q ^ r - (1 - q ^ 2) * I| ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hbound)
  have heq : q ^ r = (1 - q ^ 2) * I :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  rw [eq_div_iff (ne_of_gt h1mq2_pos)]
  linarith
/-- Signed half-momentum factor `z_ρ(k) = 2 sin(k_ρ / 2)`, with `z_ρ(k)² = spatialModeLambda (k ρ)`. -/
noncomputable def fourierHalfSin (k : Fin 4 → ℝ) (ρ : Fin 4) : ℝ :=
  2 * Real.sin (k ρ / 2)

/-- 4D lattice Laplacian Fourier symbol `Λ₄(k) = ∑_{ρ=0}^3 4 sin²(k_ρ / 2) ≥ 0`. -/
noncomputable def maxwellSymbol4D (k : Fin 4 → ℝ) : ℝ :=
  ∑ ρ : Fin 4, (fourierHalfSin k ρ) ^ 2

theorem fourierHalfSin_sq (k : Fin 4 → ℝ) (ρ : Fin 4) :
    (fourierHalfSin k ρ) ^ 2 = spatialModeLambda (k ρ) := by
  unfold fourierHalfSin spatialModeLambda
  ring

theorem maxwellSymbol4D_nonneg (k : Fin 4 → ℝ) : 0 ≤ maxwellSymbol4D k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_fourierHalfSin (ρ : Fin 4) :
    Continuous (fun k : Fin 4 → ℝ => fourierHalfSin k ρ) :=
  continuous_const.mul (Real.continuous_sin.comp ((continuous_apply ρ).div_const 2))

theorem continuous_maxwellSymbol4D : Continuous maxwellSymbol4D :=
  continuous_finsetSum _ fun ρ _ => (continuous_fourierHalfSin ρ).pow 2

/-- Real midpoint Fourier coboundary incidence coefficient `c_{ρ, (μ, ν)}(k)`. -/
noncomputable def fourierIncidence (k : Fin 4 → ℝ) (ρ : Fin 4) (π : Fin 4 × Fin 4) : ℝ :=
  if ρ = π.1 then fourierHalfSin k π.2
  else if ρ = π.2 then -fourierHalfSin k π.1
  else 0

theorem continuous_fourierIncidence (ρ : Fin 4) (π : Fin 4 × Fin 4) :
    Continuous (fun k : Fin 4 → ℝ => fourierIncidence k ρ π) := by
  unfold fourierIncidence
  split_ifs
  · exact continuous_fourierHalfSin π.2
  · exact continuous_neg.comp (continuous_fourierHalfSin π.1)
  · exact continuous_const

theorem sum_fourierIncidence_sq_of_lt (k : Fin 4 → ℝ) {π : Fin 4 × Fin 4} (hπ : π.1 < π.2) :
    (∑ ρ : Fin 4, (fourierIncidence k ρ π) ^ 2) =
      (fourierHalfSin k π.1) ^ 2 + (fourierHalfSin k π.2) ^ 2 := by
  rcases π with ⟨μ, ν⟩
  dsimp only at hπ ⊢
  rcases fin4_cases μ with rfl | rfl | rfl | rfl <;> rcases fin4_cases ν with rfl | rfl | rfl | rfl <;>
    first | omega | (rw [Fin.sum_univ_four]; simp [fourierIncidence]; try ring)

theorem sum_fourierIncidence_sq_le (k : Fin 4 → ℝ) {π : Fin 4 × Fin 4} (hπ : π.1 < π.2) :
    (∑ ρ : Fin 4, (fourierIncidence k ρ π) ^ 2) ≤ maxwellSymbol4D k := by
  rw [sum_fourierIncidence_sq_of_lt k hπ]
  have hne : π.1 ≠ π.2 := ne_of_lt hπ
  unfold maxwellSymbol4D
  have hpair : ({π.1, π.2} : Finset (Fin 4)).sum (fun ρ => (fourierHalfSin k ρ) ^ 2) =
      (fourierHalfSin k π.1) ^ 2 + (fourierHalfSin k π.2) ^ 2 :=
    Finset.sum_pair hne
  rw [← hpair]
  exact Finset.sum_le_univ_sum_of_nonneg fun ρ => sq_nonneg _

/-- Midpoint phase `k · y + k_σ / 2` of a box link `e = (y, σ)`. -/
noncomputable def boxLinkPhase {m : Fin 4 → ℕ} (k : Fin 4 → ℝ) (e : BoxLink m) : ℝ :=
  (∑ α : Fin 4, k α * ((e.1.1 α : ℕ) : ℝ)) + k e.1.2 / 2

/-- Center phase `k · y + (k_μ + k_ν) / 2` of a box plaquette `p = (y, μ, ν)`. -/
noncomputable def boxPlaqPhase {m : Fin 4 → ℕ} (k : Fin 4 → ℝ) (p : BoxPlaquette m) : ℝ :=
  (∑ α : Fin 4, k α * ((p.1.1 α : ℕ) : ℝ)) + (k p.1.2.1 + k p.1.2.2) / 2

theorem continuous_boxPlaqPhase {m : Fin 4 → ℕ} (p : BoxPlaquette m) :
    Continuous (fun k : Fin 4 → ℝ => boxPlaqPhase k p) := by
  unfold boxPlaqPhase
  refine (continuous_finsetSum _ fun α _ => (continuous_apply α).mul continuous_const).add ?_
  exact ((continuous_apply p.1.2.1).add (continuous_apply p.1.2.2)).div_const 2

private theorem sum_dot_boxShift {m : Fin 4 → ℕ} (k : Fin 4 → ℝ) (y : BoxSite m) (μ : Fin 4)
    (h : (y μ : ℕ) + 1 < m μ) :
    (∑ α : Fin 4, k α * ((boxShift y μ h α : ℕ) : ℝ)) =
      (∑ α : Fin 4, k α * ((y α : ℕ) : ℝ)) + k μ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
  have h1 : ((boxShift y μ h μ : ℕ) : ℝ) = ((y μ : ℕ) : ℝ) + 1 := by
    rw [boxShift_apply_eq]; push_cast; rfl
  have hrest : ∑ α ∈ Finset.univ.erase μ, k α * ((boxShift y μ h α : ℕ) : ℝ) =
      ∑ α ∈ Finset.univ.erase μ, k α * ((y α : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [boxShift_apply_ne y h (Finset.ne_of_mem_erase hα)]
  rw [h1, hrest]
  ring

private theorem boxLinkPhase_plaqLinks {m : Fin 4 → ℕ} (k : Fin 4 → ℝ) (p : BoxPlaquette m) :
    boxLinkPhase k (boxPlaquetteLink1 p) = boxPlaqPhase k p - k p.1.2.2 / 2 ∧
    boxLinkPhase k (boxPlaquetteLink2 p) = boxPlaqPhase k p + k p.1.2.1 / 2 ∧
    boxLinkPhase k (boxPlaquetteLink3 p) = boxPlaqPhase k p + k p.1.2.2 / 2 ∧
    boxLinkPhase k (boxPlaquetteLink4 p) = boxPlaqPhase k p - k p.1.2.1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold boxLinkPhase boxPlaqPhase boxPlaquetteLink1; dsimp only; ring
  · unfold boxLinkPhase boxPlaqPhase boxPlaquetteLink2; dsimp only
    rw [sum_dot_boxShift]; ring
  · unfold boxLinkPhase boxPlaqPhase boxPlaquetteLink3; dsimp only
    rw [sum_dot_boxShift]; ring
  · unfold boxLinkPhase boxPlaqPhase boxPlaquetteLink4; dsimp only; ring

/-- Real sine-mode link cochain generating `fourierIncidence k ρ p.1.2 * cos (boxPlaqPhase k p)`. -/
noncomputable def fourierSinLink (m : Fin 4 → ℕ) (k : Fin 4 → ℝ) (ρ : Fin 4)
    (e : BoxLink m) : ℝ :=
  if e.1.2 = ρ then -Real.sin (boxLinkPhase k e) else 0

/-- Real cosine-mode link cochain generating `fourierIncidence k ρ p.1.2 * sin (boxPlaqPhase k p)`. -/
noncomputable def fourierCosLink (m : Fin 4 → ℕ) (k : Fin 4 → ℝ) (ρ : Fin 4)
    (e : BoxLink m) : ℝ :=
  if e.1.2 = ρ then Real.cos (boxLinkPhase k e) else 0

theorem boxCoboundary_fourierSinLink {m : Fin 4 → ℕ} (k : Fin 4 → ℝ) (ρ : Fin 4)
    (p : BoxPlaquette m) :
    boxCoboundary m (fourierSinLink m k ρ) p =
      fourierIncidence k ρ p.1.2 * Real.cos (boxPlaqPhase k p) := by
  rcases boxLinkPhase_plaqLinks k p with ⟨h1, h2, h3, h4⟩
  have hne : p.1.2.1 ≠ p.1.2.2 := ne_of_lt p.2.1
  unfold boxCoboundary fourierSinLink fourierIncidence fourierHalfSin
  have hd1 : (boxPlaquetteLink1 p).1.2 = p.1.2.1 := rfl
  have hd2 : (boxPlaquetteLink2 p).1.2 = p.1.2.2 := rfl
  have hd3 : (boxPlaquetteLink3 p).1.2 = p.1.2.1 := rfl
  have hd4 : (boxPlaquetteLink4 p).1.2 = p.1.2.2 := rfl
  rw [hd1, hd2, hd3, hd4, h1, h2, h3, h4]
  by_cases hρ1 : ρ = p.1.2.1
  · subst hρ1
    simp only [↓reduceIte, hne.symm]
    have ha := Real.sin_add (boxPlaqPhase k p) (k p.1.2.2 / 2)
    have hb := Real.sin_sub (boxPlaqPhase k p) (k p.1.2.2 / 2)
    linarith
  · by_cases hρ2 : ρ = p.1.2.2
    · subst hρ2
      simp only [hρ1, ↓reduceIte, hne]
      have ha := Real.sin_add (boxPlaqPhase k p) (k p.1.2.1 / 2)
      have hb := Real.sin_sub (boxPlaqPhase k p) (k p.1.2.1 / 2)
      linarith
    · have h1' : p.1.2.1 ≠ ρ := Ne.symm hρ1
      have h2' : p.1.2.2 ≠ ρ := Ne.symm hρ2
      simp [hρ1, hρ2, h1', h2']

theorem boxCoboundary_fourierCosLink {m : Fin 4 → ℕ} (k : Fin 4 → ℝ) (ρ : Fin 4)
    (p : BoxPlaquette m) :
    boxCoboundary m (fourierCosLink m k ρ) p =
      fourierIncidence k ρ p.1.2 * Real.sin (boxPlaqPhase k p) := by
  rcases boxLinkPhase_plaqLinks k p with ⟨h1, h2, h3, h4⟩
  have hne : p.1.2.1 ≠ p.1.2.2 := ne_of_lt p.2.1
  unfold boxCoboundary fourierCosLink fourierIncidence fourierHalfSin
  have hd1 : (boxPlaquetteLink1 p).1.2 = p.1.2.1 := rfl
  have hd2 : (boxPlaquetteLink2 p).1.2 = p.1.2.2 := rfl
  have hd3 : (boxPlaquetteLink3 p).1.2 = p.1.2.1 := rfl
  have hd4 : (boxPlaquetteLink4 p).1.2 = p.1.2.2 := rfl
  rw [hd1, hd2, hd3, hd4, h1, h2, h3, h4]
  by_cases hρ1 : ρ = p.1.2.1
  · subst hρ1
    simp only [↓reduceIte, hne.symm]
    have ha := Real.cos_add (boxPlaqPhase k p) (k p.1.2.2 / 2)
    have hb := Real.cos_sub (boxPlaqPhase k p) (k p.1.2.2 / 2)
    linarith
  · by_cases hρ2 : ρ = p.1.2.2
    · subst hρ2
      simp only [hρ1, ↓reduceIte, hne]
      have ha := Real.cos_add (boxPlaqPhase k p) (k p.1.2.1 / 2)
      have hb := Real.cos_sub (boxPlaqPhase k p) (k p.1.2.1 / 2)
      linarith
    · have h1' : p.1.2.1 ≠ ρ := Ne.symm hρ1
      have h2' : p.1.2.2 ≠ ρ := Ne.symm hρ2
      simp [hρ1, hρ2, h1', h2']

/-- Real 4D infinite-volume Fourier Maxwell matrix kernel on `BoxPlaquette m`. -/
noncomputable def infMaxwellKernel {m : Fin 4 → ℕ} (k : Fin 4 → ℝ)
    (p q : BoxPlaquette m) : ℝ :=
  if maxwellSymbol4D k = 0 then 0
  else
    (Real.cos (boxPlaqPhase k p - boxPlaqPhase k q) / maxwellSymbol4D k) *
      ∑ ρ : Fin 4, fourierIncidence k ρ p.1.2 * fourierIncidence k ρ q.1.2

theorem infMaxwellKernel_symm {m : Fin 4 → ℕ} (k : Fin 4 → ℝ) (p q : BoxPlaquette m) :
    infMaxwellKernel k p q = infMaxwellKernel k q p := by
  unfold infMaxwellKernel
  split_ifs with h0
  · rfl
  · have hcos : Real.cos (boxPlaqPhase k p - boxPlaqPhase k q) =
        Real.cos (boxPlaqPhase k q - boxPlaqPhase k p) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hcos]
    congr 1
    exact Finset.sum_congr rfl fun ρ _ => mul_comm _ _

theorem measurable_infMaxwellKernel {m : Fin 4 → ℕ} (p q : BoxPlaquette m) :
    Measurable (fun k : Fin 4 → ℝ => infMaxwellKernel k p q) := by
  unfold infMaxwellKernel
  refine Measurable.ite (measurableSet_eq_fun continuous_maxwellSymbol4D.measurable measurable_const)
    measurable_const ?_
  exact (((Real.continuous_cos.comp
    ((continuous_boxPlaqPhase p).sub (continuous_boxPlaqPhase q))).measurable.div
    continuous_maxwellSymbol4D.measurable).mul
    (Finset.measurable_sum _ fun ρ _ =>
      (continuous_fourierIncidence ρ p.1.2).measurable.mul
        (continuous_fourierIncidence ρ q.1.2).measurable))

theorem abs_infMaxwellKernel_le_one {m : Fin 4 → ℕ} (k : Fin 4 → ℝ) (p q : BoxPlaquette m) :
    |infMaxwellKernel k p q| ≤ 1 := by
  unfold infMaxwellKernel
  split_ifs with h0
  · simp
  · have hΛ_pos : 0 < maxwellSymbol4D k :=
      lt_of_le_of_ne (maxwellSymbol4D_nonneg k) (Ne.symm h0)
    rw [abs_mul, abs_div, abs_of_pos hΛ_pos]
    have hsum_le : |∑ ρ : Fin 4, fourierIncidence k ρ p.1.2 * fourierIncidence k ρ q.1.2| ≤
        maxwellSymbol4D k := by
      have h1 : |∑ ρ : Fin 4, fourierIncidence k ρ p.1.2 * fourierIncidence k ρ q.1.2| ≤
          ∑ ρ : Fin 4, ((fourierIncidence k ρ p.1.2) ^ 2 + (fourierIncidence k ρ q.1.2) ^ 2) / 2 := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
        have hsq := sq_nonneg (|fourierIncidence k ρ p.1.2| - |fourierIncidence k ρ q.1.2|)
        rw [abs_mul]
        nlinarith [sq_abs (fourierIncidence k ρ p.1.2), sq_abs (fourierIncidence k ρ q.1.2)]
      have h2 : (∑ ρ : Fin 4, ((fourierIncidence k ρ p.1.2) ^ 2 + (fourierIncidence k ρ q.1.2) ^ 2) / 2) ≤
          maxwellSymbol4D k := by
        have hp := sum_fourierIncidence_sq_le k p.2.1
        have hq := sum_fourierIncidence_sq_le k q.2.1
        simp_rw [add_div]
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
        linarith
      exact le_trans h1 h2
    have hdiv_le : |Real.cos (boxPlaqPhase k p - boxPlaqPhase k q)| / maxwellSymbol4D k ≤
        1 / maxwellSymbol4D k :=
      div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (le_of_lt hΛ_pos)
    calc
      (|Real.cos (boxPlaqPhase k p - boxPlaqPhase k q)| / maxwellSymbol4D k) *
          |∑ ρ : Fin 4, fourierIncidence k ρ p.1.2 * fourierIncidence k ρ q.1.2|
          ≤ (1 / maxwellSymbol4D k) * maxwellSymbol4D k :=
            mul_le_mul hdiv_le hsum_le (abs_nonneg _) (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hΛ_pos)

theorem integrable_infMaxwellKernel {m : Fin 4 → ℕ} (p q : BoxPlaquette m) :
    Integrable (fun k : Fin 4 → ℝ => infMaxwellKernel k p q) bzMeasure4D :=
  integrable_of_bounded_meas (measurable_infMaxwellKernel p q)
    (fun k => abs_infMaxwellKernel_le_one k p q)

/-- Infinite-volume 4D lattice Maxwell matrix entry `(Q_∞)_{p, q}` on `BoxPlaquette m`. -/
noncomputable def infMaxwellEntry {m : Fin 4 → ℕ} (p q : BoxPlaquette m) : ℝ :=
  ∫ k, infMaxwellKernel k p q ∂bzMeasure4D

/-- Infinite-volume 4D lattice Maxwell operator `Q_∞` restricted to `BoxPlaquette m → ℝ`. -/
noncomputable def infMaxwellBoxOp (m : Fin 4 → ℕ) (v : BoxPlaquette m → ℝ)
    (p : BoxPlaquette m) : ℝ :=
  ∑ q : BoxPlaquette m, infMaxwellEntry p q * v q

theorem infMaxwellBoxOp_entry {m : Fin 4 → ℕ}
    (p q : BoxPlaquette m) :
    infMaxwellBoxOp m (boxPlaqDelta q) p = infMaxwellEntry p q :=
  sum_mul_genericDelta (infMaxwellEntry p) q

theorem infMaxwellBoxOp_symm {m : Fin 4 → ℕ} (u v : BoxPlaquette m → ℝ) :
    (∑ p, u p * infMaxwellBoxOp m v p) = ∑ p, infMaxwellBoxOp m u p * v p := by
  unfold infMaxwellBoxOp
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hsymm : infMaxwellEntry q p = infMaxwellEntry p q := by
    unfold infMaxwellEntry
    exact integral_congr_ae (Eventually.of_forall fun k => infMaxwellKernel_symm k q p)
  rw [hsymm]
  ring

/-- Pointwise Fourier-mode coboundary action `K(k, v)(p) = ∑ q, infMaxwellKernel k p q * v q`. -/
private theorem sum_infMaxwellKernel_eq_coboundary {m : Fin 4 → ℕ}
    (k : Fin 4 → ℝ) (v : BoxPlaquette m → ℝ) :
    ∃ η : BoxLink m → ℝ,
      (fun p : BoxPlaquette m => ∑ q : BoxPlaquette m, infMaxwellKernel k p q * v q) =
        boxCoboundary m η := by
  by_cases h0 : maxwellSymbol4D k = 0
  · refine ⟨0, ?_⟩
    funext p
    simp [infMaxwellKernel, h0, boxCoboundary]
  · let aCos : Fin 4 → ℝ := fun ρ =>
      (maxwellSymbol4D k)⁻¹ *
        ∑ q : BoxPlaquette m, v q * fourierIncidence k ρ q.1.2 * Real.cos (boxPlaqPhase k q)
    let aSin : Fin 4 → ℝ := fun ρ =>
      (maxwellSymbol4D k)⁻¹ *
        ∑ q : BoxPlaquette m, v q * fourierIncidence k ρ q.1.2 * Real.sin (boxPlaqPhase k q)
    let η : BoxLink m → ℝ := fun e =>
      ∑ ρ : Fin 4, (aCos ρ * fourierSinLink m k ρ e + aSin ρ * fourierCosLink m k ρ e)
    refine ⟨η, ?_⟩
    funext p
    have hcob : boxCoboundary m η p =
        ∑ ρ : Fin 4,
          (aCos ρ * boxCoboundary m (fourierSinLink m k ρ) p +
           aSin ρ * boxCoboundary m (fourierCosLink m k ρ) p) := by
      dsimp only [η]
      unfold boxCoboundary
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hcob]
    simp_rw [boxCoboundary_fourierSinLink, boxCoboundary_fourierCosLink]
    dsimp only [aCos, aSin]
    unfold infMaxwellKernel
    simp only [h0, ↓reduceIte]
    -- Expand cos(φ_p - φ_q) = cos φ_p cos φ_q + sin φ_p sin φ_q and match sums!
    have hlhs : (∑ q : BoxPlaquette m,
        (Real.cos (boxPlaqPhase k p - boxPlaqPhase k q) / maxwellSymbol4D k) *
          (∑ ρ : Fin 4, fourierIncidence k ρ p.1.2 * fourierIncidence k ρ q.1.2) * v q) =
        ∑ ρ : Fin 4, ∑ q : BoxPlaquette m,
          (maxwellSymbol4D k)⁻¹ * v q * fourierIncidence k ρ q.1.2 * fourierIncidence k ρ p.1.2 *
            (Real.cos (boxPlaqPhase k p) * Real.cos (boxPlaqPhase k q) +
             Real.sin (boxPlaqPhase k p) * Real.sin (boxPlaqPhase k q)) := by
      trans (∑ q : BoxPlaquette m, ∑ ρ : Fin 4,
          (maxwellSymbol4D k)⁻¹ * v q * fourierIncidence k ρ q.1.2 * fourierIncidence k ρ p.1.2 *
            (Real.cos (boxPlaqPhase k p) * Real.cos (boxPlaqPhase k q) +
             Real.sin (boxPlaqPhase k p) * Real.sin (boxPlaqPhase k q)))
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Real.cos_sub, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => by ring
      · exact Finset.sum_comm
    rw [hlhs]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring

/-- **Range Inclusion (`im(Q_∞) ⊆ im(d_B)`)**:
`boxMaxwellProj hm (infMaxwellBoxOp m v) = infMaxwellBoxOp m v` for every `v : BoxPlaquette m → ℝ`. -/
theorem boxMaxwellProj_infMaxwellBoxOp {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (v : BoxPlaquette m → ℝ) :
    boxMaxwellProj hm (infMaxwellBoxOp m v) = infMaxwellBoxOp m v := by
  have hint_kv : ∀ q : BoxPlaquette m,
      Integrable (fun k : Fin 4 → ℝ => ∑ r : BoxPlaquette m, infMaxwellKernel k q r * v r)
        bzMeasure4D :=
    fun q => integrable_finsetSum _ fun r _ => (integrable_infMaxwellKernel q r).mul_const (v r)
  have hQv_eq : ∀ q : BoxPlaquette m,
      infMaxwellBoxOp m v q =
        ∫ k, (∑ r : BoxPlaquette m, infMaxwellKernel k q r * v r) ∂bzMeasure4D := by
    intro q
    unfold infMaxwellBoxOp infMaxwellEntry
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ (fun r _ => (integrable_infMaxwellKernel q r).mul_const (v r))]
  funext p
  unfold boxMaxwellProj
  simp_rw [hQv_eq]
  -- Pull finite sums of boxMaxwellProj inside the Bochner integral over bzMeasure4D
  have hpull1 : ∀ j : Fin (Fintype.card (BoxNonTreeLink m)),
      (∑ q : BoxPlaquette m,
        boxImBasisVec hm j q *
          ∫ k, (∑ r : BoxPlaquette m, infMaxwellKernel k q r * v r) ∂bzMeasure4D) *
        boxImBasisVec hm j p =
      ∫ k, ((∑ q : BoxPlaquette m,
        boxImBasisVec hm j q * (∑ r : BoxPlaquette m, infMaxwellKernel k q r * v r)) *
        boxImBasisVec hm j p) ∂bzMeasure4D := by
    intro j
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun q _ => (hint_kv q).const_mul _), ← integral_mul_const]
  simp_rw [hpull1]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change boxMaxwellProj hm (fun q => ∑ r, infMaxwellKernel k q r * v r) p = _
    obtain ⟨η, hη⟩ := sum_infMaxwellKernel_eq_coboundary k v
    rw [hη, boxMaxwellProj_eq_self_of_coboundary hm η]
    exact (congrFun hη p).symm
  · intro j _
    exact (integrable_finsetSum _ fun q _ => (hint_kv q).const_mul _).mul_const _

/-- **Real 4D Bianchi Sum-of-Squares Contraction Identity**:
For any `z₀, z₁, z₂, z₃ ∈ ℝ` and 6 plane amplitudes `w₀₁, w₀₂, w₀₃, w₁₂, w₁₃, w₂₃ ∈ ℝ`,
the squared norm of `cᵀ w` is bounded by `(∑ z_ρ²) * (∑ w_{μν}²)`, with exact deficit equal to the
sum of squares of the four 3-cube Bianchi combinations. -/
private theorem real_bianchi_contraction_4d
    (z0 z1 z2 z3 w01 w02 w03 w12 w13 w23 : ℝ) :
    (z1 * w01 + z2 * w02 + z3 * w03) ^ 2 +
      (-z0 * w01 + z2 * w12 + z3 * w13) ^ 2 +
      (-z0 * w02 - z1 * w12 + z3 * w23) ^ 2 +
      (-z0 * w03 - z1 * w13 - z2 * w23) ^ 2 ≤
      (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2) *
        (w01 ^ 2 + w02 ^ 2 + w03 ^ 2 + w12 ^ 2 + w13 ^ 2 + w23 ^ 2) := by
  have hid :
      (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2) *
        (w01 ^ 2 + w02 ^ 2 + w03 ^ 2 + w12 ^ 2 + w13 ^ 2 + w23 ^ 2) -
      ((z1 * w01 + z2 * w02 + z3 * w03) ^ 2 +
        (-z0 * w01 + z2 * w12 + z3 * w13) ^ 2 +
        (-z0 * w02 - z1 * w12 + z3 * w23) ^ 2 +
        (-z0 * w03 - z1 * w13 - z2 * w23) ^ 2) =
      (z0 * w12 - z1 * w02 + z2 * w01) ^ 2 +
        (z0 * w13 - z1 * w03 + z3 * w01) ^ 2 +
        (z0 * w23 - z2 * w03 + z3 * w02) ^ 2 +
        (z1 * w23 - z2 * w13 + z3 * w12) ^ 2 := by
    ring
  nlinarith [hid, sq_nonneg (z0 * w12 - z1 * w02 + z2 * w01),
    sq_nonneg (z0 * w13 - z1 * w03 + z3 * w01),
    sq_nonneg (z0 * w23 - z2 * w03 + z3 * w02),
    sq_nonneg (z1 * w23 - z2 * w13 + z3 * w12)]

private abbrev Plane4D := { π : Fin 4 × Fin 4 // π.1 < π.2 }

private theorem sum_fourierIncidence_plane_sq_le (k : Fin 4 → ℝ) (W : Plane4D → ℝ) :
    (∑ ρ : Fin 4, (∑ π : Plane4D, fourierIncidence k ρ π.1 * W π) ^ 2) ≤
      maxwellSymbol4D k * ∑ π : Plane4D, (W π) ^ 2 := by
  let p01 : Plane4D := ⟨(0, 1), by decide⟩
  let p02 : Plane4D := ⟨(0, 2), by decide⟩
  let p03 : Plane4D := ⟨(0, 3), by decide⟩
  let p12 : Plane4D := ⟨(1, 2), by decide⟩
  let p13 : Plane4D := ⟨(1, 3), by decide⟩
  let p23 : Plane4D := ⟨(2, 3), by decide⟩
  have huniv : (Finset.univ : Finset Plane4D) = {p01, p02, p03, p12, p13, p23} := by
    decide
  have hsumW : ∀ f : Plane4D → ℝ,
      ∑ π : Plane4D, f π = f p01 + f p02 + f p03 + f p12 + f p13 + f p23 := by
    intro f
    rw [huniv]
    have h1 : p01 ∉ ({p02, p03, p12, p13, p23} : Finset Plane4D) := by decide
    have h2 : p02 ∉ ({p03, p12, p13, p23} : Finset Plane4D) := by decide
    have h3 : p03 ∉ ({p12, p13, p23} : Finset Plane4D) := by decide
    have h4 : p12 ∉ ({p13, p23} : Finset Plane4D) := by decide
    have h5 : p13 ∉ ({p23} : Finset Plane4D) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
    ring
  unfold maxwellSymbol4D
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp_rw [hsumW]
  dsimp only [p01, p02, p03, p12, p13, p23, fourierIncidence]
  simp only [ Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add, neg_mul]
  have hb := real_bianchi_contraction_4d
    (fourierHalfSin k 0) (fourierHalfSin k 1) (fourierHalfSin k 2) (fourierHalfSin k 3)
    (W p01) (W p02) (W p03) (W p12) (W p13) (W p23)
  linarith

theorem infMaxwellBoxOp_quad_nonneg {m : Fin 4 → ℕ} (v : BoxPlaquette m → ℝ) :
    0 ≤ ∑ p : BoxPlaquette m, v p * infMaxwellBoxOp m v p := by
  unfold infMaxwellBoxOp infMaxwellEntry
  have hpull : (∑ p : BoxPlaquette m, v p *
      ∑ q : BoxPlaquette m, (∫ k, infMaxwellKernel k p q ∂bzMeasure4D) * v q) =
      ∫ k, (∑ p : BoxPlaquette m, ∑ q : BoxPlaquette m,
        v p * infMaxwellKernel k p q * v q) ∂bzMeasure4D := by
    simp_rw [Finset.mul_sum]
    have h1 : ∀ p q : BoxPlaquette m,
        v p * ((∫ k, infMaxwellKernel k p q ∂bzMeasure4D) * v q) =
          ∫ k, (v p * infMaxwellKernel k p q * v q) ∂bzMeasure4D := by
      intro p q
      rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
    simp_rw [h1]
    have hinner : ∀ p : BoxPlaquette m,
        (∑ q : BoxPlaquette m, ∫ k, (v p * infMaxwellKernel k p q * v q) ∂bzMeasure4D) =
          ∫ k, (∑ q : BoxPlaquette m, v p * infMaxwellKernel k p q * v q) ∂bzMeasure4D :=
      fun p => (integral_finsetSum _ fun q _ =>
        ((integrable_infMaxwellKernel p q).const_mul _).mul_const _).symm
    simp_rw [hinner]
    exact (integral_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun q _ =>
        ((integrable_infMaxwellKernel p q).const_mul _).mul_const _).symm
  rw [hpull]
  refine integral_nonneg fun k => ?_
  unfold infMaxwellKernel
  by_cases h0 : maxwellSymbol4D k = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hΛ_pos : 0 < maxwellSymbol4D k :=
      lt_of_le_of_ne (maxwellSymbol4D_nonneg k) (Ne.symm h0)
    have hsq : (∑ p : BoxPlaquette m, ∑ q : BoxPlaquette m,
        v p * ((Real.cos (boxPlaqPhase k p - boxPlaqPhase k q) / maxwellSymbol4D k) *
          ∑ ρ : Fin 4, fourierIncidence k ρ p.1.2 * fourierIncidence k ρ q.1.2) * v q) =
        (maxwellSymbol4D k)⁻¹ *
          ∑ ρ : Fin 4,
            ((∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.cos (boxPlaqPhase k p)) ^ 2 +
             (∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.sin (boxPlaqPhase k p)) ^ 2) := by
      trans (∑ ρ : Fin 4, (maxwellSymbol4D k)⁻¹ *
          ((∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.cos (boxPlaqPhase k p)) ^ 2 +
           (∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.sin (boxPlaqPhase k p)) ^ 2))
      · trans (∑ p : BoxPlaquette m, ∑ q : BoxPlaquette m, ∑ ρ : Fin 4,
            (maxwellSymbol4D k)⁻¹ * v p * v q * fourierIncidence k ρ p.1.2 * fourierIncidence k ρ q.1.2 *
              (Real.cos (boxPlaqPhase k p) * Real.cos (boxPlaqPhase k q) +
               Real.sin (boxPlaqPhase k p) * Real.sin (boxPlaqPhase k q)))
        · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [Real.cos_sub, div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ => by ring
        · rw [Finset.sum_comm]
          conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [sq, sq, Finset.sum_mul, Finset.sum_mul, mul_add]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by ring
      · rw [← Finset.mul_sum]
    rw [hsq]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hΛ_pos))
      (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem infMaxwellBoxOp_quad_le {m : Fin 4 → ℕ} (v : BoxPlaquette m → ℝ) :
    (∑ p : BoxPlaquette m, v p * infMaxwellBoxOp m v p) ≤
      ∑ p : BoxPlaquette m, (v p) ^ 2 := by
  classical
  unfold infMaxwellBoxOp infMaxwellEntry
  have hpull : (∑ p : BoxPlaquette m, v p *
      ∑ q : BoxPlaquette m, (∫ k, infMaxwellKernel k p q ∂bzMeasure4D) * v q) =
      ∫ k, (∑ p : BoxPlaquette m, ∑ q : BoxPlaquette m,
        v p * infMaxwellKernel k p q * v q) ∂bzMeasure4D := by
    simp_rw [Finset.mul_sum]
    have h1 : ∀ p q : BoxPlaquette m,
        v p * ((∫ k, infMaxwellKernel k p q ∂bzMeasure4D) * v q) =
          ∫ k, (v p * infMaxwellKernel k p q * v q) ∂bzMeasure4D := by
      intro p q
      rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
    simp_rw [h1]
    have hinner : ∀ p : BoxPlaquette m,
        (∑ q : BoxPlaquette m, ∫ k, (v p * infMaxwellKernel k p q * v q) ∂bzMeasure4D) =
          ∫ k, (∑ q : BoxPlaquette m, v p * infMaxwellKernel k p q * v q) ∂bzMeasure4D :=
      fun p => (integral_finsetSum _ fun q _ =>
        ((integrable_infMaxwellKernel p q).const_mul _).mul_const _).symm
    simp_rw [hinner]
    exact (integral_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun q _ =>
        ((integrable_infMaxwellKernel p q).const_mul _).mul_const _).symm
  rw [hpull]
  let Wcos : (Fin 4 → ℝ) → Plane4D → ℝ := fun k π =>
    ∑ p ∈ Finset.univ.filter (fun p : BoxPlaquette m => (⟨p.1.2, p.2.1⟩ : Plane4D) = π),
      v p * Real.cos (boxPlaqPhase k p)
  let Wsin : (Fin 4 → ℝ) → Plane4D → ℝ := fun k π =>
    ∑ p ∈ Finset.univ.filter (fun p : BoxPlaquette m => (⟨p.1.2, p.2.1⟩ : Plane4D) = π),
      v p * Real.sin (boxPlaqPhase k p)
  have hpt : ∀ k : Fin 4 → ℝ,
      (∑ p : BoxPlaquette m, ∑ q : BoxPlaquette m, v p * infMaxwellKernel k p q * v q) ≤
        ∑ π : Plane4D, ((Wcos k π) ^ 2 + (Wsin k π) ^ 2) := by
    intro k
    unfold infMaxwellKernel
    by_cases h0 : maxwellSymbol4D k = 0
    · simp only [h0, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    · simp only [h0, ↓reduceIte]
      have hΛ_pos : 0 < maxwellSymbol4D k :=
        lt_of_le_of_ne (maxwellSymbol4D_nonneg k) (Ne.symm h0)
      have hsq : (∑ p : BoxPlaquette m, ∑ q : BoxPlaquette m,
          v p * ((Real.cos (boxPlaqPhase k p - boxPlaqPhase k q) / maxwellSymbol4D k) *
            ∑ ρ : Fin 4, fourierIncidence k ρ p.1.2 * fourierIncidence k ρ q.1.2) * v q) =
          (maxwellSymbol4D k)⁻¹ *
            ∑ ρ : Fin 4,
              ((∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.cos (boxPlaqPhase k p)) ^ 2 +
               (∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.sin (boxPlaqPhase k p)) ^ 2) := by
        trans (∑ ρ : Fin 4, (maxwellSymbol4D k)⁻¹ *
            ((∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.cos (boxPlaqPhase k p)) ^ 2 +
             (∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.sin (boxPlaqPhase k p)) ^ 2))
        · trans (∑ p : BoxPlaquette m, ∑ q : BoxPlaquette m, ∑ ρ : Fin 4,
              (maxwellSymbol4D k)⁻¹ * v p * v q * fourierIncidence k ρ p.1.2 * fourierIncidence k ρ q.1.2 *
                (Real.cos (boxPlaqPhase k p) * Real.cos (boxPlaqPhase k q) +
                 Real.sin (boxPlaqPhase k p) * Real.sin (boxPlaqPhase k q)))
          · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [Real.cos_sub, div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => by ring
          · rw [Finset.sum_comm]
            conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [sq, sq, Finset.sum_mul, Finset.sum_mul, mul_add]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => by ring
        · rw [← Finset.mul_sum]
      rw [hsq]
      have hpart_cos : ∀ ρ : Fin 4,
          (∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.cos (boxPlaqPhase k p)) =
            ∑ π : Plane4D, fourierIncidence k ρ π.1 * Wcos k π := by
        intro ρ
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : BoxPlaquette m => (⟨p.1.2, p.2.1⟩ : Plane4D))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun π _ => ?_
        dsimp only [Wcos]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hπ : p.1.2 = π.1 := congrArg Subtype.val (Finset.mem_filter.mp hp).2
        rw [hπ]; ring
      have hpart_sin : ∀ ρ : Fin 4,
          (∑ p : BoxPlaquette m, v p * fourierIncidence k ρ p.1.2 * Real.sin (boxPlaqPhase k p)) =
            ∑ π : Plane4D, fourierIncidence k ρ π.1 * Wsin k π := by
        intro ρ
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : BoxPlaquette m => (⟨p.1.2, p.2.1⟩ : Plane4D))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun π _ => ?_
        dsimp only [Wsin]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hπ : p.1.2 = π.1 := congrArg Subtype.val (Finset.mem_filter.mp hp).2
        rw [hπ]; ring
      simp_rw [hpart_cos, hpart_sin]
      rw [Finset.sum_add_distrib]
      have hbc := sum_fourierIncidence_plane_sq_le k (Wcos k)
      have hbs := sum_fourierIncidence_plane_sq_le k (Wsin k)
      have hsum_le : (∑ ρ : Fin 4, (∑ π : Plane4D, fourierIncidence k ρ π.1 * Wcos k π) ^ 2) +
          (∑ ρ : Fin 4, (∑ π : Plane4D, fourierIncidence k ρ π.1 * Wsin k π) ^ 2) ≤
          maxwellSymbol4D k * ∑ π : Plane4D, ((Wcos k π) ^ 2 + (Wsin k π) ^ 2) := by
        have hadd_π : (∑ π : Plane4D, ((Wcos k π) ^ 2 + (Wsin k π) ^ 2)) =
            (∑ π : Plane4D, (Wcos k π) ^ 2) + (∑ π : Plane4D, (Wsin k π) ^ 2) :=
          Finset.sum_add_distrib
        rw [hadd_π, mul_add]
        linarith
      calc
        (maxwellSymbol4D k)⁻¹ * _
            ≤ (maxwellSymbol4D k)⁻¹ *
              (maxwellSymbol4D k * ∑ π : Plane4D, ((Wcos k π) ^ 2 + (Wsin k π) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hΛ_pos))
        _ = ∑ π : Plane4D, ((Wcos k π) ^ 2 + (Wsin k π) ^ 2) :=
              inv_mul_cancel_left₀ (ne_of_gt hΛ_pos) _
  have hint_lhs : Integrable (fun k : Fin 4 → ℝ =>
      ∑ p : BoxPlaquette m, ∑ q : BoxPlaquette m, v p * infMaxwellKernel k p q * v q) bzMeasure4D :=
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      ((integrable_infMaxwellKernel p q).const_mul _).mul_const _
  have hcont_rhs : Continuous (fun k : Fin 4 → ℝ =>
      ∑ π : Plane4D, ((Wcos k π) ^ 2 + (Wsin k π) ^ 2)) := by
    refine continuous_finsetSum _ fun π _ => ?_
    refine ((continuous_finsetSum _ fun p _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_boxPlaqPhase p))).pow 2).add ?_
    exact (continuous_finsetSum _ fun p _ =>
      continuous_const.mul (Real.continuous_sin.comp (continuous_boxPlaqPhase p))).pow 2
  have hint_rhs : Integrable (fun k : Fin 4 → ℝ =>
      ∑ π : Plane4D, ((Wcos k π) ^ 2 + (Wsin k π) ^ 2)) bzMeasure4D := by
    refine integrable_of_bounded_meas hcont_rhs.measurable
      (C := ∑ π : Plane4D, 2 * (∑ p : BoxPlaquette m, |v p|) ^ 2) (fun k => ?_)
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine Finset.sum_le_sum fun π _ => ?_
    have hwc : |Wcos k π| ≤ ∑ p : BoxPlaquette m, |v p| := by
      dsimp only [Wcos]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun p _ => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun p => abs_nonneg (v p))
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hws : |Wsin k π| ≤ ∑ p : BoxPlaquette m, |v p| := by
      dsimp only [Wsin]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun p _ => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun p => abs_nonneg (v p))
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hc2 : (Wcos k π) ^ 2 ≤ (∑ p : BoxPlaquette m, |v p|) ^ 2 := by
      rw [← sq_abs (Wcos k π)]; exact pow_le_pow_left₀ (abs_nonneg _) hwc 2
    have hs2 : (Wsin k π) ^ 2 ≤ (∑ p : BoxPlaquette m, |v p|) ^ 2 := by
      rw [← sq_abs (Wsin k π)]; exact pow_le_pow_left₀ (abs_nonneg _) hws 2
    linarith
  have hparseval : (∫ k, (∑ π : Plane4D, ((Wcos k π) ^ 2 + (Wsin k π) ^ 2)) ∂bzMeasure4D) =
      ∑ p : BoxPlaquette m, (v p) ^ 2 := by
    have hπ_int : ∀ π : Plane4D,
        (∫ k, ((Wcos k π) ^ 2 + (Wsin k π) ^ 2) ∂bzMeasure4D) =
          ∑ p ∈ Finset.univ.filter (fun p : BoxPlaquette m => (⟨p.1.2, p.2.1⟩ : Plane4D) = π),
            (v p) ^ 2 := by
      intro π
      let Sπ := Finset.univ.filter (fun p : BoxPlaquette m => (⟨p.1.2, p.2.1⟩ : Plane4D) = π)
      have hexp : ∀ k : Fin 4 → ℝ,
          (Wcos k π) ^ 2 + (Wsin k π) ^ 2 =
            ∑ p ∈ Sπ, ∑ q ∈ Sπ,
              v p * v q *
                Real.cos (∑ α : Fin 4, (((p.1.1 α : ℕ) : ℤ) - ((q.1.1 α : ℕ) : ℤ) : ℝ) * k α) := by
        intro k
        dsimp only [Wcos, Wsin, Sπ]
        rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hpπ : p.1.2 = π.1 := congrArg Subtype.val (Finset.mem_filter.mp hp).2
        have hqπ : q.1.2 = π.1 := congrArg Subtype.val (Finset.mem_filter.mp hq).2
        have hdiff : boxPlaqPhase k p - boxPlaqPhase k q =
            ∑ α : Fin 4, (((p.1.1 α : ℕ) : ℤ) - ((q.1.1 α : ℕ) : ℤ) : ℝ) * k α := by
          unfold boxPlaqPhase
          rw [hpπ, hqπ, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          push_cast; ring
        have hcs : Real.cos (boxPlaqPhase k p) * Real.cos (boxPlaqPhase k q) +
            Real.sin (boxPlaqPhase k p) * Real.sin (boxPlaqPhase k q) =
            Real.cos (boxPlaqPhase k p - boxPlaqPhase k q) := (Real.cos_sub _ _).symm
        rw [← hdiff, ← hcs]
        ring
      simp_rw [hexp]
      have hterm_int : ∀ p q : BoxPlaquette m,
          Integrable (fun k : Fin 4 → ℝ =>
            v p * v q *
              Real.cos (∑ α : Fin 4, (((p.1.1 α : ℕ) : ℤ) - ((q.1.1 α : ℕ) : ℤ) : ℝ) * k α))
            bzMeasure4D := by
        intro p q
        refine (integrable_of_bounded_meas ?_ (fun _ => Real.abs_cos_le_one _)).const_mul _
        exact Real.continuous_cos.measurable.comp
          (Finset.measurable_sum _ fun α _ => measurable_const.mul (measurable_pi_apply α))
      rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hterm_int p q)]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [integral_finsetSum _ (fun q _ => hterm_int p q)]
      have hq_eval : ∀ q ∈ Sπ,
          (∫ k, v p * v q *
            Real.cos (∑ α : Fin 4, (((p.1.1 α : ℕ) : ℤ) - ((q.1.1 α : ℕ) : ℤ) : ℝ) * k α)
            ∂bzMeasure4D) = if q = p then (v p) ^ 2 else 0 := by
        intro q hq
        rw [integral_const_mul]
        let r_pq : Fin 4 → ℤ := fun α => ((p.1.1 α : ℕ) : ℤ) - ((q.1.1 α : ℕ) : ℤ)
        have hcast : (fun k : Fin 4 → ℝ =>
            Real.cos (∑ α : Fin 4, (((p.1.1 α : ℕ) : ℤ) - ((q.1.1 α : ℕ) : ℤ) : ℝ) * k α)) =
            fun k => Real.cos (∑ α : Fin 4, (r_pq α : ℝ) * k α) := by
          funext k; congr 1; refine Finset.sum_congr rfl fun α _ => by dsimp [r_pq]; push_cast; rfl
        rw [hcast]
        have horth := integral_bzMeasurePi_cos_intDot 4 r_pq
        change (∫ k, Real.cos (∑ α : Fin 4, (r_pq α : ℝ) * k α) ∂bzMeasure4D) = _ at horth
        rw [horth]
        by_cases hqp : q = p
        · subst hqp
          have hr0 : r_pq = 0 := by ext α; simp [r_pq]
          simp only [hr0, ↓reduceIte]; ring
        · have hr_ne : r_pq ≠ 0 := by
            intro hr0
            apply hqp
            have hpπ : p.1.2 = π.1 := congrArg Subtype.val (Finset.mem_filter.mp hp).2
            have hqπ : q.1.2 = π.1 := congrArg Subtype.val (Finset.mem_filter.mp hq).2
            have hsite : q.1.1 = p.1.1 := by
              ext α
              have hα : ((p.1.1 α : ℕ) : ℤ) - ((q.1.1 α : ℕ) : ℤ) = 0 := congrFun hr0 α
              omega
            exact Subtype.ext (Prod.ext hsite (hqπ.trans hpπ.symm))
          simp only [hr_ne, hqp, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hq_eval]
      have hpS : p ∈ Sπ := hp
      simp [hpS]
    rw [integral_finsetSum]
    · simp_rw [hπ_int]
      exact Finset.sum_fiberwise_of_maps_to
        (g := fun p : BoxPlaquette m => (⟨p.1.2, p.2.1⟩ : Plane4D))
        (fun _ _ => Finset.mem_univ _) (f := fun p => (v p) ^ 2)
    · intro π _
      have hcont_π : Continuous (fun k : Fin 4 → ℝ => (Wcos k π) ^ 2 + (Wsin k π) ^ 2) := by
        refine ((continuous_finsetSum _ fun p _ =>
          continuous_const.mul (Real.continuous_cos.comp (continuous_boxPlaqPhase p))).pow 2).add ?_
        exact (continuous_finsetSum _ fun p _ =>
          continuous_const.mul (Real.continuous_sin.comp (continuous_boxPlaqPhase p))).pow 2
      exact integrable_of_bounded_meas hcont_π.measurable
        (C := 2 * (∑ p : BoxPlaquette m, |v p|) ^ 2) (fun k => by
          rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
          have hwc : |Wcos k π| ≤ ∑ p : BoxPlaquette m, |v p| := by
            dsimp only [Wcos]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            refine le_trans (Finset.sum_le_sum fun p _ => ?_)
              (Finset.sum_le_univ_sum_of_nonneg fun p => abs_nonneg (v p))
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          have hws : |Wsin k π| ≤ ∑ p : BoxPlaquette m, |v p| := by
            dsimp only [Wsin]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            refine le_trans (Finset.sum_le_sum fun p _ => ?_)
              (Finset.sum_le_univ_sum_of_nonneg fun p => abs_nonneg (v p))
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          have hc2 : (Wcos k π) ^ 2 ≤ (∑ p : BoxPlaquette m, |v p|) ^ 2 := by
            rw [← sq_abs (Wcos k π)]; exact pow_le_pow_left₀ (abs_nonneg _) hwc 2
          have hs2 : (Wsin k π) ^ 2 ≤ (∑ p : BoxPlaquette m, |v p|) ^ 2 := by
            rw [← sq_abs (Wsin k π)]; exact pow_le_pow_left₀ (abs_nonneg _) hws 2
          linarith)
  rw [← hparseval]
  exact integral_mono hint_lhs hint_rhs hpt

/-- **Finite-Tile Projection Domination (`0 ≼ Q_∞ ≼ P_B`)**:
For every box `m` (`∀ ν, 1 ≤ m ν`) and every `v : BoxPlaquette m → ℝ`,
`0 ≤ ⟨v, infMaxwellBoxOp m v⟩ ≤ ⟨v, boxMaxwellProj hm v⟩`. -/
theorem infMaxwellBoxOp_domination {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (v : BoxPlaquette m → ℝ) :
    0 ≤ (∑ p, v p * infMaxwellBoxOp m v p) ∧
      (∑ p, v p * infMaxwellBoxOp m v p) ≤ ∑ p, v p * boxMaxwellProj hm v p :=
  projection_domination_of_range_subset
    (P := boxMaxwellProj hm) (Q := infMaxwellBoxOp m)
    (boxMaxwellProj_symm hm) (boxMaxwellProj_idem hm)
    infMaxwellBoxOp_symm infMaxwellBoxOp_quad_nonneg infMaxwellBoxOp_quad_le
    (boxMaxwellProj_infMaxwellBoxOp hm) v

private theorem bzMeasure4D_maxwellSymbol4D_eq_zero :
    bzMeasure4D { k : Fin 4 → ℝ | maxwellSymbol4D k = 0 } = 0 := by
  let S0 : Set ℝ := { θ : ℝ | Real.sin (θ / 2) = 0 }
  have h1d : bzMeasure1D S0 = 0 := by
    unfold bzMeasure1D
    rw [Measure.smul_apply, Measure.restrict_apply' measurableSet_Icc, smul_eq_mul]
    have hsub : S0 ∩ Set.Icc (-Real.pi) Real.pi ⊆ ({0} : Set ℝ) := by
      rintro θ ⟨hsin, hlo, hhi⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : Real.sin ((-θ) / 2) > 0 :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        have : Real.sin (θ / 2) = -Real.sin ((-θ) / 2) := by
          rw [show θ / 2 = -((-θ) / 2) by ring, Real.sin_neg]
        linarith [show Real.sin (θ / 2) = 0 from hsin]
      · have hpos : Real.sin (θ / 2) > 0 :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        linarith [show Real.sin (θ / 2) = 0 from hsin]
    have hvol0 : volume (S0 ∩ Set.Icc (-Real.pi) Real.pi) = 0 :=
      measure_mono_null hsub (measure_singleton (0 : ℝ))
    rw [hvol0, mul_zero]
  have hsub4 : { k : Fin 4 → ℝ | maxwellSymbol4D k = 0 } ⊆
      Set.univ.pi (fun i : Fin 4 => if i = 0 then S0 else Set.univ) := by
    intro k hk i _
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      have hle : (fourierHalfSin k 0) ^ 2 ≤ maxwellSymbol4D k :=
        Finset.single_le_sum (f := fun ρ => (fourierHalfSin k ρ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      rw [hk] at hle
      have hfz : fourierHalfSin k 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      unfold fourierHalfSin at hfz
      change Real.sin (k 0 / 2) = 0
      linarith
    · simp [hi]
  refine measure_mono_null hsub4 ?_
  unfold bzMeasure4D
  rw [Measure.pi_pi, Fin.prod_univ_four]
  simp [h1d]

/-- **Infinite-Volume Diagonal Entry `(Q_∞)_{p, p} = 1 / 2`**:
By 4D hypercubic permutation symmetry among the 4 momentum axes, every plaquette diagonal entry of
`infMaxwellBoxOp m` equals `1 / 4 + 1 / 4 = 1 / 2`. -/
theorem infMaxwellBoxOp_diag {m : Fin 4 → ℕ}
    (p : BoxPlaquette m) :
    infMaxwellBoxOp m (boxPlaqDelta p) p = 1 / 2 := by
  rw [infMaxwellBoxOp_entry]
  unfold infMaxwellEntry
  let modeFn : Fin 4 → (Fin 4 → ℝ) → ℝ := fun α k =>
    if maxwellSymbol4D k = 0 then 0 else (fourierHalfSin k α) ^ 2 / maxwellSymbol4D k
  have hmode_meas : ∀ α : Fin 4, Measurable (modeFn α) := by
    intro α
    refine Measurable.ite
      (measurableSet_eq_fun continuous_maxwellSymbol4D.measurable measurable_const)
      measurable_const
      (((continuous_fourierHalfSin α).pow 2).measurable.div continuous_maxwellSymbol4D.measurable)
  have hmode_int : ∀ α : Fin 4, Integrable (modeFn α) bzMeasure4D := by
    intro α
    refine integrable_of_bounded_meas (hmode_meas α) (C := 1) (fun k => ?_)
    dsimp only [modeFn]
    split_ifs with h0
    · simp
    · have hΛ_pos : 0 < maxwellSymbol4D k :=
        lt_of_le_of_ne (maxwellSymbol4D_nonneg k) (Ne.symm h0)
      rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hΛ_pos]
      exact div_le_one_of_le₀
        (Finset.single_le_sum (f := fun ρ => (fourierHalfSin k ρ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ α))
        (le_of_lt hΛ_pos)
  have hmode_symm : ∀ α : Fin 4, ∫ k, modeFn α k ∂bzMeasure4D = ∫ k, modeFn 0 k ∂bzMeasure4D := by
    intro α
    let σ : Fin 4 ≃ Fin 4 := Equiv.swap α 0
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin 4 => bzMeasure1D) σ
    let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ
    have hcomp : modeFn 0 ∘ Φ = modeFn α := by
      funext k
      dsimp only [Function.comp_apply, modeFn, Φ]
      have hΦ_app : ∀ ρ : Fin 4, (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ k) ρ =
          k (σ.symm ρ) := fun ρ => by
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      have hsym_eq : maxwellSymbol4D (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ k) =
          maxwellSymbol4D k := by
        unfold maxwellSymbol4D fourierHalfSin
        simp_rw [hΦ_app]
        exact Equiv.sum_comp σ.symm (fun ρ => (2 * Real.sin (k ρ / 2)) ^ 2)
      have h0_eq : (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ k) 0 = k α := by
        rw [hΦ_app 0]
        change k ((Equiv.swap α 0).symm 0) = k α
        simp
      rw [hsym_eq]
      unfold fourierHalfSin
      rw [h0_eq]
    rw [← hcomp]
    exact hmp.integral_comp' (modeFn 0)
  have hsum4 : (∑ α : Fin 4, ∫ k, modeFn α k ∂bzMeasure4D) = 1 := by
    rw [← integral_finsetSum _ (fun α _ => hmode_int α)]
    have hae : (fun k : Fin 4 → ℝ => ∑ α : Fin 4, modeFn α k) =ᵐ[bzMeasure4D] fun _ => (1 : ℝ) := by
      have hcompl : ∀ᵐ k ∂bzMeasure4D, maxwellSymbol4D k ≠ 0 := by
        rw [ae_iff]
        simpa using bzMeasure4D_maxwellSymbol4D_eq_zero
      filter_upwards [hcompl] with k hk
      dsimp only [modeFn]
      simp only [hk, ↓reduceIte, ← Finset.sum_div]
      exact div_self hk
    rw [integral_congr_ae hae]
    simp
  have hmode_quarter : ∀ α : Fin 4, ∫ k, modeFn α k ∂bzMeasure4D = 1 / 4 := by
    intro α
    rw [hmode_symm α]
    rw [Fin.sum_univ_four, hmode_symm 0, hmode_symm 1, hmode_symm 2, hmode_symm 3] at hsum4
    linarith
  have hkern_eq : ∀ k : Fin 4 → ℝ,
      infMaxwellKernel k p p = modeFn p.1.2.1 k + modeFn p.1.2.2 k := by
    intro k
    unfold infMaxwellKernel
    dsimp only [modeFn]
    split_ifs with h0
    · ring
    · rw [sub_self, Real.cos_zero, one_div]
      have hsq : (∑ ρ : Fin 4, fourierIncidence k ρ p.1.2 * fourierIncidence k ρ p.1.2) =
          (fourierHalfSin k p.1.2.1) ^ 2 + (fourierHalfSin k p.1.2.2) ^ 2 := by
        simpa [sq] using sum_fourierIncidence_sq_of_lt k p.2.1
      rw [hsq]
      ring
  simp_rw [hkern_eq]
  rw [integral_add (hmode_int p.1.2.1) (hmode_int p.1.2.2),
    hmode_quarter p.1.2.1, hmode_quarter p.1.2.2]
  norm_num

/-! ## Section 5: Axial `(1, 2)`-Plaquette Propagator Identity & Interior Discrepancy Sum Bound -/

/-- Base `(1, 2)`-plaquette at box site `x` (`(x 1 : ℕ) + 1 < m 1` and `(x 2 : ℕ) + 1 < m 2`). -/
def boxAxialPlaq0 {m : Fin 4 → ℕ} (x : BoxSite m)
    (hx1 : (x 1 : ℕ) + 1 < m 1) (hx2 : (x 2 : ℕ) + 1 < m 2) : BoxPlaquette m :=
  ⟨(x, (1, 2)), ⟨(by decide : (1 : Fin 4) < 2), hx1, hx2⟩⟩

/-- Time-shifted `(1, 2)`-plaquette at `x + r e₀` (`(x 0 : ℕ) + r < m 0`). -/
def boxAxialPlaqR {m : Fin 4 → ℕ} (x : BoxSite m) (r : ℕ)
    (hx0 : (x 0 : ℕ) + r < m 0) (hx1 : (x 1 : ℕ) + 1 < m 1) (hx2 : (x 2 : ℕ) + 1 < m 2) :
    BoxPlaquette m :=
  ⟨(Function.update x 0 ⟨(x 0 : ℕ) + r, hx0⟩, (1, 2)),
    ⟨(by decide : (1 : Fin 4) < 2), by simpa using hx1, by simpa using hx2⟩⟩

/-- **Exact Infinite-Volume Axial `(1, 2)`-Plaquette Entry**:
`(infMaxwellBoxOp m (boxPlaqDelta (boxAxialPlaqR x r ...))) (boxAxialPlaq0 x ...) = freeMaxwellAxialPropagator r`. -/
theorem infMaxwellBoxOp_axial {m : Fin 4 → ℕ}
    (x : BoxSite m) (r : ℕ)
    (hx0 : (x 0 : ℕ) + r < m 0) (hx1 : (x 1 : ℕ) + 1 < m 1) (hx2 : (x 2 : ℕ) + 1 < m 2) :
    infMaxwellBoxOp m (boxPlaqDelta (boxAxialPlaqR x r hx0 hx1 hx2))
      (boxAxialPlaq0 x hx1 hx2) =
      freeMaxwellAxialPropagator r := by
  rw [infMaxwellBoxOp_entry, ← integral_bzMeasure3D_freeMaxwellIntegrand r]
  unfold infMaxwellEntry
  let p0 := boxAxialPlaq0 x hx1 hx2
  let pr := boxAxialPlaqR x r hx0 hx1 hx2
  -- Push bzMeasure4D to bzMeasure3D.prod bzMeasure1D via piFinSuccAbove 0 followed by prodComm
  have hmp0 := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => bzMeasure1D) 0
  have hmp_swap : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) × ℝ)
      (bzMeasure1D.prod bzMeasure3D) (bzMeasure3D.prod bzMeasure1D) :=
    MeasureTheory.Measure.measurePreserving_swap
  let Ψ : (Fin 4 → ℝ) ≃ᵐ (Fin 3 → ℝ) × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans MeasurableEquiv.prodComm
  have hmp : MeasurePreserving Ψ bzMeasure4D (bzMeasure3D.prod bzMeasure1D) :=
    hmp_swap.comp hmp0
  let g : (Fin 3 → ℝ) × ℝ → ℝ := fun z => infMaxwellKernel (Ψ.symm z) p0 pr
  have hcomp : (fun k : Fin 4 → ℝ => infMaxwellKernel k p0 pr) = g ∘ Ψ := by
    funext k; simp [g]
  rw [hcomp]
  refine Eq.trans (hmp.integral_comp' g) ?_
  have hg_int : Integrable g (bzMeasure3D.prod bzMeasure1D) :=
    integrable_of_bounded_meas ((measurable_infMaxwellKernel p0 pr).comp Ψ.symm.measurable)
      (fun z => abs_infMaxwellKernel_le_one (Ψ.symm z) p0 pr)
  rw [integral_prod g hg_int]
  refine integral_congr_ae (Eventually.of_forall fun p_sp => ?_)
  -- Evaluate the 1D time-frequency integral over θ : ℝ for fixed spatial momentum p_sp : Fin 3 → ℝ
  have hΨ_symm0 : ∀ θ : ℝ, Ψ.symm (p_sp, θ) 0 = θ := fun θ => by
    simp [Ψ, MeasurableEquiv.prodComm, MeasurableEquiv.piFinSuccAbove]
  have hΨ_symm_succ : ∀ (θ : ℝ) (j : Fin 3), Ψ.symm (p_sp, θ) (Fin.succ j) = p_sp j :=
    fun θ j => by
      simp [Ψ, MeasurableEquiv.prodComm, MeasurableEquiv.piFinSuccAbove]
  have hkern_eval : ∀ θ : ℝ,
      g (p_sp, θ) =
        if 4 * (Real.sin (θ / 2)) ^ 2 + spatialSymbol p_sp = 0 then 0
        else
          ((spatialModeLambda (p_sp 0) + spatialModeLambda (p_sp 1)) *
            Real.cos ((r : ℝ) * θ)) /
            (4 * (Real.sin (θ / 2)) ^ 2 + spatialSymbol p_sp) := by
    intro θ
    dsimp only [g]
    let k := Ψ.symm (p_sp, θ)
    have hk0 : k 0 = θ := hΨ_symm0 θ
    have hk1 : k 1 = p_sp 0 := hΨ_symm_succ θ 0
    have hk2 : k 2 = p_sp 1 := hΨ_symm_succ θ 1
    have hk3 : k 3 = p_sp 2 := hΨ_symm_succ θ 2
    have hsym4 : maxwellSymbol4D k = 4 * (Real.sin (θ / 2)) ^ 2 + spatialSymbol p_sp := by
      unfold maxwellSymbol4D spatialSymbol
      rw [Fin.sum_univ_four, Fin.sum_univ_three]
      simp only [fourierHalfSin_sq, hk0, hk1, hk2, hk3]
      unfold spatialModeLambda
      ring
    have hphase : boxPlaqPhase k p0 - boxPlaqPhase k pr = -((r : ℝ) * θ) := by
      unfold boxPlaqPhase
      dsimp only [p0, pr, boxAxialPlaq0, boxAxialPlaqR]
      rw [add_sub_add_right_eq_sub, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), hk0]
      push_cast; ring
    have hinc : (∑ ρ : Fin 4, fourierIncidence k ρ p0.1.2 * fourierIncidence k ρ pr.1.2) =
        spatialModeLambda (p_sp 0) + spatialModeLambda (p_sp 1) := by
      have hp12 : p0.1.2 = (1, 2) := rfl
      have hq12 : pr.1.2 = (1, 2) := rfl
      rw [hp12, hq12]
      simp_rw [← sq]
      rw [sum_fourierIncidence_sq_of_lt k (π := (1, 2)) (by decide),
        fourierHalfSin_sq, fourierHalfSin_sq, hk1, hk2]
    unfold infMaxwellKernel
    rw [hsym4, hphase, Real.cos_neg, hinc]
    split_ifs with h0
    · rfl
    · ring
  simp_rw [hkern_eval]
  by_cases hΛ0 : spatialSymbol p_sp = 0
  · have hnum0 : spatialModeLambda (p_sp 0) + spatialModeLambda (p_sp 1) = 0 := by
      have hge := spatialSymbol_nonneg p_sp
      unfold spatialSymbol at hΛ0
      rw [Fin.sum_univ_three] at hΛ0
      linarith [spatialModeLambda_nonneg (p_sp 0), spatialModeLambda_nonneg (p_sp 1),
        spatialModeLambda_nonneg (p_sp 2)]
    have hzero_fn : ∀ θ : ℝ,
        (if 4 * (Real.sin (θ / 2)) ^ 2 + spatialSymbol p_sp = 0 then 0
         else ((spatialModeLambda (p_sp 0) + spatialModeLambda (p_sp 1)) *
           Real.cos ((r : ℝ) * θ)) / (4 * (Real.sin (θ / 2)) ^ 2 + spatialSymbol p_sp)) = 0 := by
      intro θ; rw [hnum0, zero_mul, zero_div, ite_self]
    simp_rw [hzero_fn]
    simp [freeMaxwellIntegrand, hΛ0]
  · have hΛ_pos : 0 < spatialSymbol p_sp :=
      lt_of_le_of_ne (spatialSymbol_nonneg p_sp) (Ne.symm hΛ0)
    let q := maxwellTimeBase (spatialSymbol p_sp)
    have hq_pos : 0 < q := maxwellTimeBase_pos (le_of_lt hΛ_pos)
    have hq_lt1 : q < 1 := maxwellTimeBase_lt_one hΛ_pos
    have hfn_eq : (fun θ : ℝ =>
        if 4 * (Real.sin (θ / 2)) ^ 2 + spatialSymbol p_sp = 0 then 0
        else ((spatialModeLambda (p_sp 0) + spatialModeLambda (p_sp 1)) *
          Real.cos ((r : ℝ) * θ)) / (4 * (Real.sin (θ / 2)) ^ 2 + spatialSymbol p_sp)) =
        fun θ : ℝ =>
          ((spatialModeLambda (p_sp 0) + spatialModeLambda (p_sp 1)) * q) *
            (Real.cos ((r : ℝ) * θ) / (1 - 2 * q * Real.cos θ + q ^ 2)) := by
      funext θ
      have hden_pos : 0 < 4 * (Real.sin (θ / 2)) ^ 2 + spatialSymbol p_sp := by
        nlinarith [sq_nonneg (Real.sin (θ / 2))]
      simp only [ne_of_gt hden_pos, ↓reduceIte]; rw [ maxwellTimeResolvent_factor (le_of_lt hΛ_pos) θ]
      change _ / (q⁻¹ * (1 - 2 * q * Real.cos θ + q ^ 2)) = _
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      have h1mq_pos : 0 < 1 - q := by linarith
      have hp_pos : 0 < 1 - 2 * q * Real.cos θ + q ^ 2 := by
        have : Real.cos θ ≤ 1 := Real.cos_le_one θ
        nlinarith [sq_pos_of_pos h1mq_pos]
      field_simp [hq_ne, ne_of_gt hp_pos]
    rw [hfn_eq, integral_const_mul, integral_bzMeasure1D_poisson_cos (le_of_lt hq_pos) hq_lt1 r]
    unfold freeMaxwellIntegrand
    simp only [hΛ0, ↓reduceIte]
    change ((spatialModeLambda (p_sp 0) + spatialModeLambda (p_sp 1)) * q) *
        (q ^ r / (1 - q ^ 2)) =
      ((spatialModeLambda (p_sp 0) + spatialModeLambda (p_sp 1)) /
        Real.sqrt (spatialSymbol p_sp * (4 + spatialSymbol p_sp))) * q ^ r
    have hinv_sub : q⁻¹ - q = Real.sqrt (spatialSymbol p_sp * (4 + spatialSymbol p_sp)) :=
      maxwellTimeBase_inv_sub (le_of_lt hΛ_pos)
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have h1mq2_pos : 0 < 1 - q ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (spatialSymbol p_sp * (4 + spatialSymbol p_sp)) :=
      Real.sqrt_pos.mpr (mul_pos hΛ_pos (by linarith))
    have hrel : 1 - q ^ 2 = q * Real.sqrt (spatialSymbol p_sp * (4 + spatialSymbol p_sp)) := by
      rw [← hinv_sub]; field_simp [hq_ne]
    rw [hrel]
    field_simp [hq_ne, ne_of_gt hsqrt_pos]

/-- Base sites `x : BoxSite m` (including boundary/corner sites such as `x = 0`) for which both
axial `(1, 2)`-plaquettes `p(x)` at `x` and `q(x)` at `x + r e_0` lie inside `BoxPlaquette m`
(`(x 0 : ℕ) + r < m 0 ∧ (x 1 : ℕ) + 1 < m 1 ∧ (x 2 : ℕ) + 1 < m 2`). -/
def boxAxialSites (m : Fin 4 → ℕ) (r : ℕ) : Finset (BoxSite m) :=
  Finset.univ.filter fun x : BoxSite m =>
    (x 0 : ℕ) + r < m 0 ∧ (x 1 : ℕ) + 1 < m 1 ∧ (x 2 : ℕ) + 1 < m 2

theorem mem_boxAxialSites {m : Fin 4 → ℕ} {r : ℕ} {x : BoxSite m} :
    x ∈ boxAxialSites m r ↔
      (x 0 : ℕ) + r < m 0 ∧ (x 1 : ℕ) + 1 < m 1 ∧ (x 2 : ℕ) + 1 < m 2 := by
  simp [boxAxialSites]

/-- **Lower Bound on the Number of Box-Contained Axial Pairs**:
When every side length satisfies `n ≤ m ν`, `4 ≤ n`, and `4 * r ≤ n`, the box contains at least
`n⁴ / 8` axial `(1, 2)`-plaquette pairs at separation `r`. -/
theorem card_boxAxialSites_ge {m : Fin 4 → ℕ} {n r : ℕ}
    (hn : 4 ≤ n) (hr : 4 * r ≤ n) (hm : ∀ ν, n ≤ m ν) :
    ((n : ℝ) ^ 4) / 8 ≤ ((boxAxialSites m r).card : ℝ) := by
  have hm0 := hm 0; have hm1 := hm 1; have hm2 := hm 2; have hm3 := hm 3
  let k0 : ℕ := m 0 - r
  let k1 : ℕ := m 1 - 1
  let k2 : ℕ := m 2 - 1
  let k3 : ℕ := m 3
  have hk0 : k0 + r ≤ m 0 := by omega
  have hk1 : k1 + 1 ≤ m 1 := by omega
  have hk2 : k2 + 1 ≤ m 2 := by omega
  let BoxSub := Fin k0 × Fin k1 × Fin k2 × Fin k3
  let emb : BoxSub → BoxSite m := fun ⟨a0, a1, a2, a3⟩ ν =>
    if h0 : ν = 0 then h0 ▸ ⟨a0.1, lt_of_lt_of_le a0.2 (Nat.sub_le _ _)⟩
    else if h1 : ν = 1 then h1 ▸ ⟨a1.1, lt_of_lt_of_le a1.2 (Nat.sub_le _ _)⟩
    else if h2 : ν = 2 then h2 ▸ ⟨a2.1, lt_of_lt_of_le a2.2 (Nat.sub_le _ _)⟩
    else
      have h3 : ν = 3 := by rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> first | contradiction | rfl
      h3 ▸ a3
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h
    have h0 := congrArg (fun v : BoxSite m => (v 0 : ℕ)) h
    have h1 := congrArg (fun v : BoxSite m => (v 1 : ℕ)) h
    have h2 := congrArg (fun v : BoxSite m => (v 2 : ℕ)) h
    have h3 := congrArg (fun v : BoxSite m => (v 3 : ℕ)) h
    simp only [emb, Fin.isValue, Fin.reduceEq, ↓reduceDIte] at h0 h1 h2 h3
    ext <;> assumption
  have hemb_mem : ∀ z : BoxSub, emb z ∈ boxAxialSites m r := by
    rintro ⟨a0, a1, a2, a3⟩
    rw [mem_boxAxialSites]
    have e0 : (emb (a0, a1, a2, a3) 0 : ℕ) = a0.1 := by simp [emb]
    have e1 : (emb (a0, a1, a2, a3) 1 : ℕ) = a1.1 := by simp [emb]
    have e2 : (emb (a0, a1, a2, a3) 2 : ℕ) = a2.1 := by simp [emb]
    rw [e0, e1, e2]
    have := a0.2; have := a1.2; have := a2.2
    exact ⟨by omega, by omega, by omega⟩
  have hcard_ge : k0 * k1 * k2 * k3 ≤ (boxAxialSites m r).card := by
    have h1 : (Finset.univ.map ⟨emb, hemb_inj⟩).card ≤ (boxAxialSites m r).card :=
      Finset.card_le_card fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨z, _, rfl⟩
        exact hemb_mem z
    rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at h1
    linarith [show k0 * (k1 * (k2 * k3)) = k0 * k1 * k2 * k3 by ring]
  have h2k0 : n ≤ 2 * k0 := by omega
  have h2k1 : n ≤ 2 * k1 := by omega
  have h2k2 : n ≤ 2 * k2 := by omega
  have hk3_ge : n ≤ k3 := hm3
  have hprod_nat : n ^ 4 ≤ 8 * (k0 * k1 * k2 * k3) := by
    calc
      n ^ 4 = n * n * n * n := by ring
      _ ≤ (2 * k0) * (2 * k1) * (2 * k2) * k3 := by gcongr
      _ = 8 * (k0 * k1 * k2 * k3) := by ring
  have hprod_real : (n : ℝ) ^ 4 ≤ 8 * ((boxAxialSites m r).card : ℝ) := by
    exact_mod_cast le_trans hprod_nat (Nat.mul_le_mul_left 8 hcard_ge)
  linarith

/-- **Pointwise PSD Off-Diagonal Entry Bound for `P_B - Q_∞ ≽ 0`**:
For every `p, q : BoxPlaquette m`,
`|boxMaxwellProj hm (boxPlaqDelta q) p - infMaxwellBoxOp m (boxPlaqDelta q) p| ≤
  ((D_B e_p) p + (D_B e_q) q) / 2` and `0 ≤ (D_B e_p) p`. -/
theorem abs_boxMaxwellProj_sub_infMaxwellBoxOp_le {m : Fin 4 → ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (p q : BoxPlaquette m) :
    let diagDeficit : BoxPlaquette m → ℝ := fun s =>
      boxMaxwellProj hm (boxPlaqDelta s) s - infMaxwellBoxOp m (boxPlaqDelta s) s
    0 ≤ diagDeficit p ∧
      |boxMaxwellProj hm (boxPlaqDelta q) p - infMaxwellBoxOp m (boxPlaqDelta q) p| ≤
        (diagDeficit p + diagDeficit q) / 2 := by
  intro diagDeficit
  let D : (BoxPlaquette m → ℝ) → (BoxPlaquette m → ℝ) := fun v s =>
    boxMaxwellProj hm v s - infMaxwellBoxOp m v s
  have hD_lin_add : ∀ u w : BoxPlaquette m → ℝ,
      D (fun s => u s + w s) = fun s => D u s + D w s := by
    intro u w; funext s
    dsimp only [D]
    unfold boxMaxwellProj infMaxwellBoxOp
    simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
    ring
  have hD_lin_sub : ∀ u w : BoxPlaquette m → ℝ,
      D (fun s => u s - w s) = fun s => D u s - D w s := by
    intro u w; funext s
    dsimp only [D]
    unfold boxMaxwellProj infMaxwellBoxOp
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
    ring
  have hD_symm : ∀ u w : BoxPlaquette m → ℝ,
      (∑ s, u s * D w s) = ∑ s, D u s * w s := by
    intro u w
    dsimp only [D]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [boxMaxwellProj_symm hm u w, infMaxwellBoxOp_symm u w]
  have hD_nn : ∀ v : BoxPlaquette m → ℝ, 0 ≤ ∑ s, v s * D v s := by
    intro v
    dsimp only [D]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith [(infMaxwellBoxOp_domination hm v).2]
  have hD_delta : ∀ a b : BoxPlaquette m,
      (∑ s, boxPlaqDelta a s * D (boxPlaqDelta b) s) = D (boxPlaqDelta b) a :=
    fun a b => sum_genericDelta_mul a (D (boxPlaqDelta b))
  refine ⟨?_, ?_⟩
  · have h0 := hD_nn (boxPlaqDelta p)
    rwa [hD_delta p p] at h0
  · have hp_plus := hD_nn (fun s => boxPlaqDelta p s + boxPlaqDelta q s)
    have hp_minus := hD_nn (fun s => boxPlaqDelta p s - boxPlaqDelta q s)
    rw [hD_lin_add] at hp_plus
    rw [hD_lin_sub] at hp_minus
    have hexp_plus : (∑ s, (boxPlaqDelta p s + boxPlaqDelta q s) *
        (D (boxPlaqDelta p) s + D (boxPlaqDelta q) s)) =
        diagDeficit p + diagDeficit q + 2 * D (boxPlaqDelta q) p := by
      have h1 : (∑ s, (boxPlaqDelta p s + boxPlaqDelta q s) *
          (D (boxPlaqDelta p) s + D (boxPlaqDelta q) s)) =
          (∑ s, boxPlaqDelta p s * D (boxPlaqDelta p) s) +
          (∑ s, boxPlaqDelta p s * D (boxPlaqDelta q) s) +
          (∑ s, boxPlaqDelta q s * D (boxPlaqDelta p) s) +
          (∑ s, boxPlaqDelta q s * D (boxPlaqDelta q) s) := by
        simp_rw [ ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h1, hD_symm (boxPlaqDelta q) (boxPlaqDelta p)]
      have hsym_pq : (∑ s, D (boxPlaqDelta q) s * boxPlaqDelta p s) =
          ∑ s, boxPlaqDelta p s * D (boxPlaqDelta q) s :=
        Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [hsym_pq, hD_delta p p, hD_delta p q, hD_delta q q]
      dsimp only [diagDeficit, D]; ring
    have hexp_minus : (∑ s, (boxPlaqDelta p s - boxPlaqDelta q s) *
        (D (boxPlaqDelta p) s - D (boxPlaqDelta q) s)) =
        diagDeficit p + diagDeficit q - 2 * D (boxPlaqDelta q) p := by
      have h1 : (∑ s, (boxPlaqDelta p s - boxPlaqDelta q s) *
          (D (boxPlaqDelta p) s - D (boxPlaqDelta q) s)) =
          (∑ s, boxPlaqDelta p s * D (boxPlaqDelta p) s) -
          (∑ s, boxPlaqDelta p s * D (boxPlaqDelta q) s) -
          (∑ s, boxPlaqDelta q s * D (boxPlaqDelta p) s) +
          (∑ s, boxPlaqDelta q s * D (boxPlaqDelta q) s) := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h1, hD_symm (boxPlaqDelta q) (boxPlaqDelta p)]
      have hsym_pq : (∑ s, D (boxPlaqDelta q) s * boxPlaqDelta p s) =
          ∑ s, boxPlaqDelta p s * D (boxPlaqDelta q) s :=
        Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [hsym_pq, hD_delta p p, hD_delta p q, hD_delta q q]
      dsimp only [diagDeficit, D]; ring
    rw [hexp_plus] at hp_plus
    rw [hexp_minus] at hp_minus
    rw [abs_le]
    exact ⟨by dsimp only [D] at hp_plus; linarith, by dsimp only [D] at hp_minus; linarith⟩

/-- **Total Box-Summed Axial Propagator Discrepancy Bound (`≤ 16 n³ + 1`)**:
Summing `|(P_B)_{p(x), q(x)} - freeMaxwellAxialPropagator r|` over all box-contained axial pair base
sites `x ∈ boxAxialSites m r` (`1 ≤ m ν ≤ 2n`) is bounded by `Tr(P_B - Q_∞) ≤ 16 * n³ + 1`. -/
theorem sum_abs_boxMaxwellProj_sub_propagator_le {m : Fin 4 → ℕ} {n : ℕ}
   
    (hm_pos : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n) (r : ℕ) :
    (∑ x ∈ (boxAxialSites m r).attach,
      |boxMaxwellProj hm_pos
          (boxPlaqDelta (boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
            (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2))
          (boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2) -
        freeMaxwellAxialPropagator r|) ≤
      16 * (n : ℝ) ^ 3 + 1 := by
  let diagDeficit : BoxPlaquette m → ℝ := fun s =>
    boxMaxwellProj hm_pos (boxPlaqDelta s) s - infMaxwellBoxOp m (boxPlaqDelta s) s
  have hdiag_nn : ∀ s : BoxPlaquette m, 0 ≤ diagDeficit s :=
    fun s => (abs_boxMaxwellProj_sub_infMaxwellBoxOp_le hm_pos s s).1
  have hpt : ∀ x : { x // x ∈ boxAxialSites m r },
      |boxMaxwellProj hm_pos
          (boxPlaqDelta (boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
            (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2))
          (boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2) -
        freeMaxwellAxialPropagator r| ≤
        (diagDeficit (boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2) +
         diagDeficit (boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
           (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2)) / 2 := by
    intro x
    rw [← infMaxwellBoxOp_axial x.1 r (mem_boxAxialSites.mp x.2).1
      (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2]
    exact (abs_boxMaxwellProj_sub_infMaxwellBoxOp_le hm_pos _ _).2
  let f0 : { x // x ∈ boxAxialSites m r } → BoxPlaquette m :=
    fun x => boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
  let fr : { x // x ∈ boxAxialSites m r } → BoxPlaquette m :=
    fun x => boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
      (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
  have hf0_inj : Function.Injective f0 := by
    intro x y h
    have hx := congrArg (fun p : BoxPlaquette m => p.1.1) h
    exact Subtype.ext hx
  have hfr_inj : Function.Injective fr := by
    intro x y h
    have hx := congrArg (fun p : BoxPlaquette m => p.1.1) h
    apply Subtype.ext
    refine funext fun ν => ?_
    by_cases hν : ν = 0
    · subst hν
      have h0 := congrArg (fun z : BoxSite m => (z 0 : ℕ)) hx
      dsimp only [fr, boxAxialPlaqR] at h0
      simp only [Function.update_self] at h0
      exact Fin.ext (Nat.add_right_cancel h0)
    · have h1 := congrArg (fun z : BoxSite m => z ν) hx
      dsimp only [fr, boxAxialPlaqR] at h1
      simpa [hν] using h1
  have hsum0 : (∑ x ∈ (boxAxialSites m r).attach, diagDeficit (f0 x)) ≤
      ∑ s : BoxPlaquette m, diagDeficit s := by
    have hmap := Finset.sum_map (boxAxialSites m r).attach ⟨f0, hf0_inj⟩ diagDeficit
    change (∑ y ∈ (boxAxialSites m r).attach.map ⟨f0, hf0_inj⟩, diagDeficit y) =
      ∑ x ∈ (boxAxialSites m r).attach, diagDeficit (f0 x) at hmap
    rw [← hmap]
    exact Finset.sum_le_univ_sum_of_nonneg hdiag_nn
  have hsumr : (∑ x ∈ (boxAxialSites m r).attach, diagDeficit (fr x)) ≤
      ∑ s : BoxPlaquette m, diagDeficit s := by
    have hmap := Finset.sum_map (boxAxialSites m r).attach ⟨fr, hfr_inj⟩ diagDeficit
    change (∑ y ∈ (boxAxialSites m r).attach.map ⟨fr, hfr_inj⟩, diagDeficit y) =
      ∑ x ∈ (boxAxialSites m r).attach, diagDeficit (fr x) at hmap
    rw [← hmap]
    exact Finset.sum_le_univ_sum_of_nonneg hdiag_nn
  have htrace : (∑ s : BoxPlaquette m, diagDeficit s) ≤ 16 * (n : ℝ) ^ 3 + 1 := by
    dsimp only [diagDeficit]
    rw [Finset.sum_sub_distrib, boxMaxwellProj_trace hm_pos]
    simp_rw [infMaxwellBoxOp_diag]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_boxNonTreeLink_cast hm_pos,
      show (Fintype.card (BoxPlaquette m) : ℝ) * (1 / 2) =
        (Fintype.card (BoxPlaquette m) : ℝ) / 2 by ring]
    exact boxEuler_boundary_deficit_le hm_pos hm_le
  calc
    (∑ x ∈ (boxAxialSites m r).attach, _)
        ≤ ∑ x ∈ (boxAxialSites m r).attach, ((diagDeficit (f0 x) + diagDeficit (fr x)) / 2) :=
          Finset.sum_le_sum fun x _ => hpt x
    _ = ((∑ x ∈ (boxAxialSites m r).attach, diagDeficit (f0 x)) +
         (∑ x ∈ (boxAxialSites m r).attach, diagDeficit (fr x))) / 2 := by
          simp_rw [add_div]
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    _ ≤ ∑ s : BoxPlaquette m, diagDeficit s := by linarith
    _ ≤ 16 * (n : ℝ) ^ 3 + 1 := htrace

/-- **Box-Summed Finite-Tile `𝔰𝔲(N)` Quadratic Wick Covariance Lower Bound**:
Summing `((N² - 1) / 2) * (∑ k, boxImBasisVec hm k (p(x)) * boxImBasisVec hm k (q(x)))²` over all
box-contained axial pair base sites `x ∈ boxAxialSites m r` (`1 ≤ m ν ≤ 2n`) is at least
`card(boxAxialSites m r) * suNFreeMaxwellWickCovariance N r - (N² - 1) * (16 * n³ + 1)`. -/
theorem sum_wick_boxMaxwellProj_ge {N : ℕ} {m : Fin 4 → ℕ} {n : ℕ}
   
    (hm_pos : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n) (r : ℕ) :
    ((boxAxialSites m r).card : ℝ) * suNFreeMaxwellWickCovariance N r -
      ((N ^ (2 : ℕ) - 1 : ℕ) : ℝ) * (16 * (n : ℝ) ^ 3 + 1) ≤
      ∑ x ∈ (boxAxialSites m r).attach,
        (((N ^ (2 : ℕ) - 1 : ℕ) : ℝ) / 2) *
          (∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
            boxImBasisVec hm_pos k
              (boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2) *
            boxImBasisVec hm_pos k
              (boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
                (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2)) ^ 2 := by
  let D : ℝ := ((N ^ (2 : ℕ) - 1 : ℕ) : ℝ)
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  have hg_abs_le1 : |freeMaxwellAxialPropagator r| ≤ 1 := by
    rw [← integral_bzMeasure3D_freeMaxwellIntegrand r]
    have hpt : ∀ p : Fin 3 → ℝ, |freeMaxwellIntegrand r p| ≤ 1 := by
      intro p
      rw [abs_of_nonneg (freeMaxwellIntegrand_nonneg r p)]
      by_cases h0 : spatialSymbol p = 0
      · simp [freeMaxwellIntegrand, h0]
      · unfold freeMaxwellIntegrand
        simp only [h0, ↓reduceIte]
        have hΛ_pos : 0 < spatialSymbol p :=
          lt_of_le_of_ne (spatialSymbol_nonneg p) (Ne.symm h0)
        have hnum_le : spatialModeLambda (p 0) + spatialModeLambda (p 1) ≤
            Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) := by
          have h1 : spatialModeLambda (p 0) + spatialModeLambda (p 1) ≤ spatialSymbol p := by
            unfold spatialSymbol; rw [Fin.sum_univ_three]; linarith [spatialModeLambda_nonneg (p 2)]
          have h2 : spatialSymbol p ≤ Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) := by
            exact Real.le_sqrt_of_sq_le (by nlinarith)
          exact le_trans h1 h2
        have hden_pos : 0 < Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) :=
          Real.sqrt_pos.mpr (mul_pos hΛ_pos (by linarith))
        have hfrac_le1 : (spatialModeLambda (p 0) + spatialModeLambda (p 1)) /
            Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) ≤ 1 :=
          (div_le_one hden_pos).mpr hnum_le
        have hpow_le1 : (maxwellTimeBase (spatialSymbol p)) ^ r ≤ 1 :=
          pow_le_one₀ (le_of_lt (maxwellTimeBase_pos (le_of_lt hΛ_pos)))
            (maxwellTimeBase_le_one (le_of_lt hΛ_pos))
        calc
          _ ≤ 1 * 1 := mul_le_mul hfrac_le1 hpow_le1
              (pow_nonneg (le_of_lt (maxwellTimeBase_pos (le_of_lt hΛ_pos))) r) zero_le_one
          _ = 1 := one_mul 1
    calc
      |∫ p, freeMaxwellIntegrand r p ∂bzMeasure3D|
          = ‖∫ p, freeMaxwellIntegrand r p ∂bzMeasure3D‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p, ‖freeMaxwellIntegrand r p‖ ∂bzMeasure3D := norm_integral_le_integral_norm _
      _ ≤ ∫ _p, (1 : ℝ) ∂bzMeasure3D := by
            refine integral_mono ?_ (integrable_const 1) (fun p => by
              rw [Real.norm_eq_abs]; exact hpt p)
            exact (integrable_of_bounded_meas (continuous_freeMaxwellIntegrand r).measurable hpt).norm
      _ = 1 := by simp
  have hpt_wick : ∀ x : { x // x ∈ boxAxialSites m r },
      suNFreeMaxwellWickCovariance N r -
        D * |boxMaxwellProj hm_pos
          (boxPlaqDelta (boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
            (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2))
          (boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2) -
          freeMaxwellAxialPropagator r| ≤
      (D / 2) *
        (∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
          boxImBasisVec hm_pos k
            (boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2) *
          boxImBasisVec hm_pos k
            (boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
              (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2)) ^ 2 := by
    intro x
    let p := boxAxialPlaq0 x.1 (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
    let q := boxAxialPlaqR x.1 r (mem_boxAxialSites.mp x.2).1
      (mem_boxAxialSites.mp x.2).2.1 (mem_boxAxialSites.mp x.2).2.2
    have hentry : (∑ k : Fin (Fintype.card (BoxNonTreeLink m)),
        boxImBasisVec hm_pos k p * boxImBasisVec hm_pos k q) =
        boxMaxwellProj hm_pos (boxPlaqDelta q) p := by
      rw [boxMaxwellProj_entry]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hentry]
    set a : ℝ := boxMaxwellProj hm_pos (boxPlaqDelta q) p
    set b : ℝ := freeMaxwellAxialPropagator r
    have ha_abs_le1 : |a| ≤ 1 := by
      dsimp only [a]
      rw [boxMaxwellProj_entry]
      have h1 : |∑ k, boxImBasisVec hm_pos k q * boxImBasisVec hm_pos k p| ≤
          ∑ k, ((boxImBasisVec hm_pos k q) ^ 2 + (boxImBasisVec hm_pos k p) ^ 2) / 2 := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
        have hsq := sq_nonneg (|boxImBasisVec hm_pos k q| - |boxImBasisVec hm_pos k p|)
        rw [abs_mul]
        nlinarith [sq_abs (boxImBasisVec hm_pos k q), sq_abs (boxImBasisVec hm_pos k p)]
      have hq1 := boxMaxwellProj_diag_le_one hm_pos q
      have hp1 := boxMaxwellProj_diag_le_one hm_pos p
      simp_rw [add_div] at h1
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at h1
      linarith
    have hdiff_sq : b ^ 2 - a ^ 2 ≤ 2 * |a - b| := by
      have hsum_abs : |a + b| ≤ 2 :=
        le_trans (abs_add_le a b) (by linarith [ha_abs_le1, hg_abs_le1])
      have hprod : |b ^ 2 - a ^ 2| ≤ 2 * |a - b| := by
        have h1 : b ^ 2 - a ^ 2 = -(a + b) * (a - b) := by ring
        rw [h1, abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_right hsum_abs (abs_nonneg _)
      exact le_trans (le_abs_self _) hprod
    unfold suNFreeMaxwellWickCovariance
    change (D / 2) * b ^ 2 - D * |a - b| ≤ (D / 2) * a ^ 2
    have hmul := mul_le_mul_of_nonneg_left hdiff_sq (by positivity : 0 ≤ D / 2)
    linarith
  have hsum_pt := Finset.sum_le_sum (s := (boxAxialSites m r).attach) (fun x _ => hpt_wick x)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_pt
  have hsum_err := mul_le_mul_of_nonneg_left
    (sum_abs_boxMaxwellProj_sub_propagator_le hm_pos hm_le r) hD_nn
  dsimp only [D] at hsum_pt hsum_err
  linarith

end TruthMines.YangMills4DPlaquetteCorrelationLength
