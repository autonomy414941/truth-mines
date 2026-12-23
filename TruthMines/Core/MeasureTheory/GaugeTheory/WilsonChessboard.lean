module

public import TruthMines.Core.MeasureTheory.GaugeTheory.OSReflectionPositivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionPositivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSlabGeometry

/-!
# Periodic Dihedral Chessboard Inequalities and Multi-Slab Large-Field Bounds on 4D Wilson Lattices

Formalizes the classical real-valued periodic reflection-positivity chessboard correlation
inequality (J. Fröhlich and E. H. Lieb, *Phase transitions in anisotropic lattice spin systems*,
Commun. Math. Phys. **60** (1978), 233–267, Section II.B, Theorem 2.2(1); J. Fröhlich, R. Israel,
E. H. Lieb, and B. Simon, *Phase transitions and reflection positivity. I. General theory and long
range lattice models*, Commun. Math. Phys. **62** (1978), 1–34, Section 4, Theorem 4.1, Eq. (4.3);
see also M. Biskup, *Reflection positivity and phase transitions in lattice spin models*, Lecture
Notes in Mathematics **1970**, Springer, 2009 / `arXiv:math-ph/0610025`, Section 5.3, Theorem 5.8)
and applies it to both site-hyperplane and link-hyperplane reflection positivity on 4D periodic
`SU(N)` Wilson lattices (K. Osterwalder and E. Seiler, *Gauge field theories on the lattice*, Ann.
Phys. **110** (1978), 440–471, Section III; E. Seiler, *Gauge Theories as a Problem of Constructive
Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics **159**, Springer, 1982,
Part I, Section 2):

1. **Abstract Periodic Dihedral Chessboard Theorem on `ZMod (2 * M)` (`abs_chessboard_zmod_two_mul_pow_le`)**:
   - For every `M ≥ 1` (arbitrary even circumference `2 * M`, not restricted to powers of `2`), any
     involution `conj : α → α`, and any real functional `Z : (ZMod (2 * M) → α) → ℝ` invariant under
     unit cyclic shift `t ↦ t + 1` and satisfying reflection nonnegativity and Cauchy–Schwarz across
     `{0, …, M - 1} | {M, …, 2 * M - 1}` (`(Z w)^2 ≤ Z (reflectPosWord conj w) * Z (reflectNegWord conj w)`),
     every configuration `w : ZMod (2 * M) → α` satisfies the real-valued periodic chessboard bound
     `|Z w| ^ (2 * M) ≤ ∏ t : ZMod (2 * M), Z (homAltWord conj (w t))` (without asserting the
     additional multilinear seminorm conclusion of Fröhlich–Israel–Lieb–Simon Theorem 4.1).
2. **Site-Hyperplane Temporal-Slab Chessboard Inequality (`abs_wilsonExpectation_slabChessboard_pow_le`)**:
   - On any 4D periodic `SU(N)` Wilson torus with `L 0 = 2 * M` (`1 ≤ M`) and any real coupling
     `β ∈ ℝ`, continuous observables `f_0, …, f_{2M-1}` supported on temporal slab `0`
     (`IsTemporalSlabZeroLink`) satisfy the `2 * M`-factor periodic chessboard bound against their
     alternating reflected slab tilings, reducing to homogeneous slab tilings whenever each `f_t` is
     invariant under `slabReflectObs` (in particular for arbitrary continuous functions of temporal
     plaquette real traces).
3. **Link-Hyperplane Spatial-Slice Chessboard Inequality (`abs_wilsonExpectation_spatialSliceChessboard_pow_le`)**:
   - On any 4D periodic `SU(N)` Wilson torus with `L 0 = 2 * M` (`2 ≤ M`) and ferromagnetic coupling
     `0 ≤ β`, continuous gauge-invariant observables `g_0, …, g_{2M-1}` supported on spatial slice
     `x_0 = 0` satisfy the homogeneous `2 * M`-factor periodic chessboard bound directly (with no
     reflection conjugation, since `linkReflectConfig` acts on spatial links without inversion).
4. **Multi-Slab Peierls Large-Field Exponential and Tail Bounds
   (`wilsonExpectation_prod_exp_temporalSlabDefect_pow_le`,
   `wilsonMeasure_forall_temporalSlabDefect_ge_pow_le`)**:
   - For `1 ≤ N`, `0 ≤ β`, `L 0 = 2 * M` (`1 ≤ M`), and any subset `S : Finset (ZMod (L 0))` of
     temporal slabs, applying the temporal-slab chessboard inequality to
     `exp (β * temporalSlabDefect t U)` controls simultaneous multi-slab defect exponentials and
     `wilsonMeasure` large-field probabilities by `(partitionFunction N L β)⁻¹` and `exp (-β * δ)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Abstract Periodic Dihedral Chessboard Theorem on `ZMod (2 * M)` -/

/-- Positive-half reflection duplication of a `2 * M`-periodic word across `{0, …, M - 1}`:
keeps `w t` for `t.val < M` and places `conj (w (-t - 1))` on `M ≤ t.val < 2 * M`. -/
def reflectPosWord {α : Type*} {M : ℕ} [NeZero M] (conj : α → α)
    (w : ZMod (2 * M) → α) (t : ZMod (2 * M)) : α :=
  if t.val < M then w t else conj (w (-t - 1))

/-- Negative-half reflection duplication of a `2 * M`-periodic word across `{M, …, 2 * M - 1}`:
keeps `w t` for `M ≤ t.val < 2 * M` and places `conj (w (-t - 1))` on `t.val < M`. -/
def reflectNegWord {α : Type*} {M : ℕ} [NeZero M] (conj : α → α)
    (w : ZMod (2 * M) → α) (t : ZMod (2 * M)) : α :=
  if t.val < M then conj (w (-t - 1)) else w t

/-- Homogeneous alternating `2 * M`-periodic word `(a, conj a, a, conj a, …)`. -/
def homAltWord {α : Type*} {M : ℕ} [NeZero M] (conj : α → α)
    (a : α) (t : ZMod (2 * M)) : α :=
  if t.val % 2 = 0 then a else conj a

private theorem zmod_two_mul_neg_sub_one_lt_iff {M : ℕ} [NeZero M] (t : ZMod (2 * M)) :
    (-t - 1).val < M ↔ ¬(t.val < M) := by
  have hlt : t.val < 2 * M := ZMod.val_lt t
  rw [zmod_val_neg_sub_one]
  omega

private theorem prod_filter_lt_neg_sub_one {M : ℕ} [NeZero M] (φ : ZMod (2 * M) → ℝ) :
    (∏ s ∈ Finset.univ.filter (fun s : ZMod (2 * M) => s.val < M), φ (-s - 1)) =
      ∏ t ∈ Finset.univ.filter (fun t : ZMod (2 * M) => ¬(t.val < M)), φ t := by
  refine Finset.prod_bij (fun s _ => -s - 1) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    intro hlt
    exact ((zmod_two_mul_neg_sub_one_lt_iff s).mp hlt) hs
  · intro s₁ _ s₂ _ heq
    calc
      s₁ = -(-s₁ - 1) - 1 := by ring
      _ = -(-s₂ - 1) - 1 := by rw [heq]
      _ = s₂ := by ring
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨-t - 1, (zmod_two_mul_neg_sub_one_lt_iff t).mpr ht, by ring⟩
  · intros; rfl

private theorem prod_filter_not_lt_neg_sub_one {M : ℕ} [NeZero M] (φ : ZMod (2 * M) → ℝ) :
    (∏ t ∈ Finset.univ.filter (fun t : ZMod (2 * M) => ¬(t.val < M)), φ (-t - 1)) =
      ∏ s ∈ Finset.univ.filter (fun s : ZMod (2 * M) => s.val < M), φ s := by
  simpa only [show ∀ s : ZMod (2 * M), -(-s - 1) - 1 = s by intro s; ring] using
    (prod_filter_lt_neg_sub_one (M := M) (fun s => φ (-s - 1))).symm

private theorem zmod_two_mul_shift_invariant {α : Type*} {M : ℕ} [NeZero M]
    {Z : (ZMod (2 * M) → α) → ℝ}
    (hrot : ∀ w : ZMod (2 * M) → α, Z (fun t => w (t + 1)) = Z w) :
    ∀ (k : ℕ) (w : ZMod (2 * M) → α), Z (fun t => w (t + (k : ZMod (2 * M)))) = Z w
  | 0, w => by simp
  | k + 1, w => by
      have hstep : (fun t : ZMod (2 * M) => w (t + ((k + 1 : ℕ) : ZMod (2 * M)))) =
          fun t => (fun s => w (s + (k : ZMod (2 * M)))) (t + 1) := by
        funext t; push_cast; congr 1; ring
      rw [hstep, hrot (fun s => w (s + (k : ZMod (2 * M)))),
        zmod_two_mul_shift_invariant hrot k w]

private theorem zmod_two_mul_shift_eq {α : Type*} {M : ℕ} [NeZero M]
    {Z : (ZMod (2 * M) → α) → ℝ}
    (hrot : ∀ w : ZMod (2 * M) → α, Z (fun t => w (t + 1)) = Z w)
    (τ : ZMod (2 * M)) (w : ZMod (2 * M) → α) :
    Z (fun t => w (t + τ)) = Z w := by
  rw [← ZMod.natCast_zmod_val τ]
  exact zmod_two_mul_shift_invariant hrot τ.val w

private theorem homAltWord_shift_one {α : Type*} {M : ℕ} [NeZero M]
    {conj : α → α} (hconj : ∀ a, conj (conj a) = a) (a : α) :
    (fun t : ZMod (2 * M) => homAltWord conj a (t + 1)) = homAltWord conj (conj a) := by
  funext t
  have hlt : t.val < 2 * M := ZMod.val_lt t
  unfold homAltWord
  by_cases hwrap : t.val + 1 < 2 * M
  · have hv : (t + 1).val = t.val + 1 := by
      have hc : t + 1 = (((t.val + 1 : ℕ) : ZMod (2 * M))) := by simp
      rw [hc, ZMod.val_natCast_of_lt hwrap]
    rw [hv]
    by_cases hp : t.val % 2 = 0
    · have hp1 : ¬((t.val + 1) % 2 = 0) := by omega
      simp [hp, hp1]
    · have hp1 : (t.val + 1) % 2 = 0 := by omega
      simp [hp, hp1, hconj a]
  · have htop : t.val + 1 = 2 * M := by omega
    have hz : t + 1 = 0 := by
      have hc : t + 1 = (((t.val + 1 : ℕ) : ZMod (2 * M))) := by simp
      rw [hc, htop, ZMod.natCast_self]
    have hp : ¬(t.val % 2 = 0) := by omega
    simp [hz, ZMod.val_zero, hp, hconj a]

private theorem reflectPosWord_homAltWord {α : Type*} {M : ℕ} [NeZero M]
    {conj : α → α} (hconj : ∀ a, conj (conj a) = a) (a : α) :
    reflectPosWord (M := M) conj (homAltWord (M := M) conj a) =
      homAltWord (M := M) conj a := by
  funext t
  have hlt : t.val < 2 * M := ZMod.val_lt t
  unfold reflectPosWord homAltWord
  by_cases ht : t.val < M
  · simp [ht]
  · have hneg : (-t - 1).val = 2 * M - 1 - t.val := zmod_val_neg_sub_one t
    simp only [ht, ↓reduceIte, hneg]
    by_cases hp : t.val % 2 = 0
    · have hq : ¬((2 * M - 1 - t.val) % 2 = 0) := by omega
      simp [hp, hq, hconj a]
    · have hq : (2 * M - 1 - t.val) % 2 = 0 := by omega
      simp [hp, hq]

private def hasAltPrefix {α : Type*} {M : ℕ} [NeZero M] (conj : α → α)
    (u : ZMod (2 * M) → α) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → u (j : ZMod (2 * M)) = (if j % 2 = 0 then u 0 else conj (u 0))

private theorem hasAltPrefix_one {α : Type*} {M : ℕ} [NeZero M] (conj : α → α)
    (u : ZMod (2 * M) → α) : hasAltPrefix conj u 1 := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp

private theorem eq_homAltWord_of_hasAltPrefix_two_mul {α : Type*} {M : ℕ} [NeZero M]
    (conj : α → α) {u : ZMod (2 * M) → α} (h : hasAltPrefix conj u (2 * M)) :
    u = homAltWord conj (u 0) := by
  funext t
  have hlt : t.val < 2 * M := ZMod.val_lt t
  have ht := h t.val hlt
  rw [ZMod.natCast_zmod_val] at ht
  simpa [homAltWord] using ht

private theorem prod_denom_reflect {α : Type*} {M : ℕ} [NeZero M]
    {conj : α → α} {d : α → ℝ} (hd_conj : ∀ a, d (conj a) = d a)
    (u : ZMod (2 * M) → α) :
    (∏ t : ZMod (2 * M), d (reflectPosWord conj u t)) *
      (∏ t : ZMod (2 * M), d (reflectNegWord conj u t)) =
      (∏ t : ZMod (2 * M), d (u t)) ^ 2 := by
  let P : Finset (ZMod (2 * M)) := Finset.univ.filter fun t => t.val < M
  let Q : Finset (ZMod (2 * M)) := Finset.univ.filter fun t => ¬(t.val < M)
  have hsplit : ∀ f : ZMod (2 * M) → ℝ,
      (∏ t : ZMod (2 * M), f t) = (∏ t ∈ P, f t) * (∏ t ∈ Q, f t) := fun f =>
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : ZMod (2 * M) => t.val < M) f).symm
  have hPos : (∏ t : ZMod (2 * M), d (reflectPosWord conj u t)) = (∏ t ∈ P, d (u t)) ^ 2 := by
    rw [hsplit]
    have h1 : (∏ t ∈ P, d (reflectPosWord conj u t)) = ∏ t ∈ P, d (u t) := by
      refine Finset.prod_congr rfl fun t ht => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp [reflectPosWord, ht]
    have h2 : (∏ t ∈ Q, d (reflectPosWord conj u t)) = ∏ t ∈ P, d (u t) := by
      have hq : (∏ t ∈ Q, d (reflectPosWord conj u t)) = ∏ t ∈ Q, d (u (-t - 1)) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [reflectPosWord, ht, hd_conj]
      rw [hq, prod_filter_not_lt_neg_sub_one (fun x => d (u x))]
    rw [h1, h2, sq]
  have hNeg : (∏ t : ZMod (2 * M), d (reflectNegWord conj u t)) = (∏ t ∈ Q, d (u t)) ^ 2 := by
    rw [hsplit]
    have h1 : (∏ t ∈ P, d (reflectNegWord conj u t)) = ∏ t ∈ Q, d (u t) := by
      have hp : (∏ t ∈ P, d (reflectNegWord conj u t)) = ∏ t ∈ P, d (u (-t - 1)) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [reflectNegWord, ht, hd_conj]
      rw [hp, prod_filter_lt_neg_sub_one (fun x => d (u x))]
    have h2 : (∏ t ∈ Q, d (reflectNegWord conj u t)) = ∏ t ∈ Q, d (u t) := by
      refine Finset.prod_congr rfl fun t ht => ?_
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp [reflectNegWord, ht]
    rw [h1, h2, sq]
  rw [hPos, hNeg, hsplit (fun t => d (u t)), mul_pow]

private theorem chessboard_fintype_pow_le {α : Type*} [Fintype α] [Nonempty α]
    {M : ℕ} [NeZero M] (conj : α → α) (hconj : ∀ a, conj (conj a) = a)
    (Z : (ZMod (2 * M) → α) → ℝ)
    (hrot : ∀ u : ZMod (2 * M) → α, Z (fun t => u (t + 1)) = Z u)
    (hrefl_nn : ∀ u : ZMod (2 * M) → α, 0 ≤ Z (reflectPosWord conj u))
    (hrefl_cs : ∀ u : ZMod (2 * M) → α,
      (Z u) ^ 2 ≤ Z (reflectPosWord conj u) * Z (reflectNegWord conj u))
    (u₀ : ZMod (2 * M) → α) :
    |Z u₀| ^ (2 * M) ≤ ∏ t : ZMod (2 * M), Z (homAltWord conj (u₀ t)) := by
  have hM_pos : 0 < M := NeZero.pos M
  have hhom_nn : ∀ a : α, 0 ≤ Z (homAltWord conj a) := fun a => by
    rw [← reflectPosWord_homAltWord hconj a]
    exact hrefl_nn _
  have hhom_conj : ∀ a : α, Z (homAltWord conj (conj a)) = Z (homAltWord conj a) := fun a => by
    rw [← homAltWord_shift_one hconj a, hrot]
  have heps : ∀ ε : ℝ, 0 < ε →
      (Z u₀) ^ (2 * M) ≤ ∏ t : ZMod (2 * M), (Z (homAltWord conj (u₀ t)) + ε) := by
    intro ε hε
    let d : α → ℝ := fun a => Z (homAltWord conj a) + ε
    have hd_pos : ∀ a : α, 0 < d a := fun a => add_pos_of_nonneg_of_pos (hhom_nn a) hε
    have hd_conj : ∀ a : α, d (conj a) = d a := fun a => by simp [d, hhom_conj a]
    have hprod_pos : ∀ u : ZMod (2 * M) → α, 0 < ∏ t : ZMod (2 * M), d (u t) :=
      fun u => Finset.prod_pos fun t _ => hd_pos (u t)
    let Ψ : (ZMod (2 * M) → α) → ℝ :=
      fun u => (Z u) ^ (2 * M) / (∏ t : ZMod (2 * M), d (u t))
    have hΨ_nn : ∀ u, 0 ≤ Ψ u := fun u => by
      have hnum : 0 ≤ (Z u) ^ (2 * M) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) M
      exact div_nonneg hnum (le_of_lt (hprod_pos u))
    have hΨ_shift : ∀ (τ : ZMod (2 * M)) (u : ZMod (2 * M) → α),
        Ψ (fun t => u (t + τ)) = Ψ u := by
      intro τ u
      unfold Ψ
      rw [zmod_two_mul_shift_eq hrot τ u]
      congr 1
      exact Fintype.prod_equiv (Equiv.addRight τ) _ _ (fun _ => rfl)
    have hΨ_cs : ∀ u : ZMod (2 * M) → α,
        (Ψ u) ^ 2 ≤ Ψ (reflectPosWord conj u) * Ψ (reflectNegWord conj u) := by
      intro u
      unfold Ψ
      rw [div_pow, div_mul_div_comm, prod_denom_reflect hd_conj u]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : ((Z u) ^ (2 * M)) ^ 2 = ((Z u) ^ 2) ^ (2 * M) := by ring
      have h2 : (Z (reflectPosWord conj u) * Z (reflectNegWord conj u)) ^ (2 * M) =
          (Z (reflectPosWord conj u)) ^ (2 * M) * (Z (reflectNegWord conj u)) ^ (2 * M) :=
        mul_pow _ _ _
      rw [h1, ← h2]
      exact pow_le_pow_left₀ (sq_nonneg _) (hrefl_cs u) (2 * M)
    obtain ⟨u_max, _, hu_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (ZMod (2 * M) → α)) Ψ Finset.univ_nonempty
    set μ := Ψ u_max
    have hΨ_le_μ : ∀ u, Ψ u ≤ μ := fun u => hu_max u (Finset.mem_univ u)
    by_cases hμ_pos : 0 < μ
    · have hmax_reflPos : ∀ u, Ψ u = μ → Ψ (reflectPosWord conj u) = μ := by
        intro u hu
        have hcs := hΨ_cs u
        rw [hu] at hcs
        have hle1 := hΨ_le_μ (reflectPosWord conj u)
        have hle2 := hΨ_le_μ (reflectNegWord conj u)
        have hnn1 := hΨ_nn (reflectPosWord conj u)
        have hnn2 := hΨ_nn (reflectNegWord conj u)
        by_contra hne
        have hlt1 : Ψ (reflectPosWord conj u) < μ := lt_of_le_of_ne hle1 hne
        have hstrict : Ψ (reflectPosWord conj u) * Ψ (reflectNegWord conj u) < μ ^ 2 := by
          by_cases h0 : Ψ (reflectNegWord conj u) = 0
          · rw [h0, mul_zero]; exact sq_pos_of_pos hμ_pos
          · have hpos2 : 0 < Ψ (reflectNegWord conj u) := lt_of_le_of_ne hnn2 (Ne.symm h0)
            calc
              Ψ (reflectPosWord conj u) * Ψ (reflectNegWord conj u)
                  < μ * Ψ (reflectNegWord conj u) := mul_lt_mul_of_pos_right hlt1 hpos2
              _ ≤ μ * μ := mul_le_mul_of_nonneg_left hle2 (le_of_lt hμ_pos)
              _ = μ ^ 2 := (sq μ).symm
        linarith
      have hex_run : ∀ n : ℕ, ∃ u : ZMod (2 * M) → α,
          Ψ u = μ ∧ hasAltPrefix conj u (min (2 * M) (n + 1)) := by
        intro n
        induction n with
        | zero =>
            refine ⟨u_max, rfl, ?_⟩
            have hmin : min (2 * M) 1 = 1 := Nat.min_eq_right (by omega)
            rw [hmin]
            exact hasAltPrefix_one conj u_max
        | succ n ih =>
            rcases ih with ⟨u, hu_μ, hrun⟩
            set k := min (2 * M) (n + 1)
            have hk_pos : 1 ≤ k := by simp [k]; omega
            by_cases hk_full : k = 2 * M
            · refine ⟨u, hu_μ, ?_⟩
              have hmin : min (2 * M) (n + 2) = 2 * M := by omega
              rwa [hmin, ← hk_full]
            · have hk_lt : k < 2 * M := by
                have hle : k ≤ 2 * M := Nat.min_le_left _ _
                omega
              by_cases hkM : k ≤ M
              · let sh : ZMod (2 * M) := ((M - k : ℕ) : ZMod (2 * M))
                let u₁ : ZMod (2 * M) → α := fun t => u (t - sh)
                have hu₁_μ : Ψ u₁ = μ := by
                  have : u₁ = fun t => u (t + (-sh)) := by funext t; simp [u₁, sub_eq_add_neg]
                  rw [this, hΨ_shift (-sh) u, hu_μ]
                let u₂ := reflectPosWord conj u₁
                have hu₂_μ : Ψ u₂ = μ := hmax_reflPos u₁ hu₁_μ
                let u₃ : ZMod (2 * M) → α := fun t => u₂ (t + sh)
                have hu₃_μ : Ψ u₃ = μ := (hΨ_shift sh u₂).trans hu₂_μ
                have hu₃_0 : u₃ 0 = u 0 := by
                  have hltM : M - k < M := by omega
                  have hval : sh.val = M - k := ZMod.val_natCast_of_lt (by omega)
                  simp only [u₃, zero_add, u₂, reflectPosWord, hval, hltM, ↓reduceIte, u₁, sub_self]
                have hu₃_run : hasAltPrefix conj u₃ (2 * k) := by
                  intro j hj
                  rw [hu₃_0]
                  have hj_lt_2M : (M - k) + j < 2 * M := by omega
                  have hcast_eq : (j : ZMod (2 * M)) + sh =
                      (((M - k + j : ℕ) : ZMod (2 * M))) := by
                    simp only [sh]; push_cast; ring
                  have hval_add : ((j : ZMod (2 * M)) + sh).val = M - k + j := by
                    rw [hcast_eq]; exact ZMod.val_natCast_of_lt hj_lt_2M
                  by_cases hj_k : j < k
                  · have hltM : ((j : ZMod (2 * M)) + sh).val < M := by omega
                    simp only [u₃, u₂, reflectPosWord, hltM, ↓reduceIte, u₁, add_sub_cancel_right]
                    exact hrun j hj_k
                  · have hgeM : ¬(((j : ZMod (2 * M)) + sh).val < M) := by omega
                    simp only [u₃, u₂, reflectPosWord, hgeM, ↓reduceIte, u₁]
                    have hpartner : (-((j : ZMod (2 * M)) + sh) - 1) - sh =
                        (((2 * k - 1 - j : ℕ) : ZMod (2 * M))) := by
                      have h1 : -(((M - k + j : ℕ) : ZMod (2 * M))) - 1 -
                          (((M - k : ℕ) : ZMod (2 * M))) =
                          (((2 * k - 1 - j : ℕ) : ZMod (2 * M))) := by
                        have hnat : (2 * k - 1 - j) + (M - k + j) + 1 + (M - k) = 2 * M := by
                          omega
                        have hzero : (((2 * M : ℕ) : ZMod (2 * M))) = 0 := ZMod.natCast_self _
                        have hcast_sum :
                            (((2 * k - 1 - j : ℕ) : ZMod (2 * M))) +
                              (((M - k + j : ℕ) : ZMod (2 * M))) + 1 +
                              (((M - k : ℕ) : ZMod (2 * M))) = 0 := by
                          exact_mod_cast (by rw [hnat]; exact hzero)
                        linear_combination -hcast_sum
                      rwa [hcast_eq]
                    rw [hpartner, hrun (2 * k - 1 - j) (by omega)]
                    by_cases hp : j % 2 = 0
                    · have hq : ¬((2 * k - 1 - j) % 2 = 0) := by omega
                      simp [hp, hq, hconj (u 0)]
                    · have hq : (2 * k - 1 - j) % 2 = 0 := by omega
                      simp [hp, hq]
                refine ⟨u₃, hu₃_μ, ?_⟩
                intro j hj
                exact hu₃_run j (by omega)
              · let u₂ := reflectPosWord conj u
                have hu₂_μ : Ψ u₂ = μ := hmax_reflPos u hu_μ
                have hu₂_0 : u₂ 0 = u 0 := by
                  simp [u₂, reflectPosWord, ZMod.val_zero, hM_pos]
                have hu₂_run : hasAltPrefix conj u₂ (2 * M) := by
                  intro j hj
                  rw [hu₂_0]
                  have hj_val : ((j : ZMod (2 * M))).val = j := ZMod.val_natCast_of_lt hj
                  by_cases hjM : j < M
                  · have hltM : ((j : ZMod (2 * M))).val < M := by omega
                    simp only [u₂, reflectPosWord, hltM, ↓reduceIte]
                    exact hrun j (by omega)
                  · have hgeM : ¬(((j : ZMod (2 * M))).val < M) := by omega
                    simp only [u₂, reflectPosWord, hgeM, ↓reduceIte]
                    have hpartner : (-(j : ZMod (2 * M)) - 1) =
                        (((2 * M - 1 - j : ℕ) : ZMod (2 * M))) := by
                      have hval_p : (-(j : ZMod (2 * M)) - 1).val = 2 * M - 1 - j := by
                        rw [zmod_val_neg_sub_one, hj_val]
                      rw [← ZMod.natCast_zmod_val (-(j : ZMod (2 * M)) - 1), hval_p]
                    rw [hpartner, hrun (2 * M - 1 - j) (by omega)]
                    by_cases hp : j % 2 = 0
                    · have hq : ¬((2 * M - 1 - j) % 2 = 0) := by omega
                      simp [hp, hq, hconj (u 0)]
                    · have hq : (2 * M - 1 - j) % 2 = 0 := by omega
                      simp [hp, hq]
                refine ⟨u₂, hu₂_μ, ?_⟩
                intro j hj
                exact hu₂_run j (by omega)
      obtain ⟨u_hom, hu_hom_μ, hfull⟩ := hex_run (2 * M)
      have hmin_eq : min (2 * M) (2 * M + 1) = 2 * M := Nat.min_eq_left (by omega)
      rw [hmin_eq] at hfull
      have heq_hom : u_hom = homAltWord conj (u_hom 0) :=
        eq_homAltWord_of_hasAltPrefix_two_mul conj hfull
      have hμ_le_one : μ ≤ 1 := by
        rw [← hu_hom_μ]
        unfold Ψ
        rw [div_le_iff₀ (hprod_pos u_hom), one_mul]
        have hd_const : ∀ t : ZMod (2 * M), d (u_hom t) = Z u_hom + ε := by
          intro t
          conv_lhs => rw [heq_hom]
          unfold homAltWord
          by_cases hp : t.val % 2 = 0
          · simp [hp, d, ← heq_hom]
          · simp [hp, hd_conj, d, ← heq_hom]
        simp_rw [hd_const, Finset.prod_const, Finset.card_univ, ZMod.card]
        have hZ_nn : 0 ≤ Z u_hom := by
          rw [heq_hom]; exact hhom_nn (u_hom 0)
        exact pow_le_pow_left₀ hZ_nn (by linarith) (2 * M)
      have hΨ₀_le_one : Ψ u₀ ≤ 1 := (hΨ_le_μ u₀).trans hμ_le_one
      exact (div_le_one (hprod_pos u₀)).mp hΨ₀_le_one
    · have hΨ₀_le_zero : Ψ u₀ ≤ 0 := (hΨ_le_μ u₀).trans (not_lt.mp hμ_pos)
      have hΨ₀_eq_zero : Ψ u₀ = 0 := le_antisymm hΨ₀_le_zero (hΨ_nn u₀)
      have hΨ₀_le_one : Ψ u₀ ≤ 1 := by linarith
      exact (div_le_one (hprod_pos u₀)).mp hΨ₀_le_one
  have habs_pow : |Z u₀| ^ (2 * M) = (Z u₀) ^ (2 * M) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [habs_pow]
  have hcont : Continuous (fun ε : ℝ =>
      ∏ t : ZMod (2 * M), (Z (homAltWord conj (u₀ t)) + ε)) :=
    continuous_finsetProd Finset.univ fun t _ => continuous_const.add continuous_id
  have htend : Tendsto (fun n : ℕ =>
      ∏ t : ZMod (2 * M), (Z (homAltWord conj (u₀ t)) + (1 / ((n : ℝ) + 1))))
      atTop (nhds (∏ t : ZMod (2 * M), Z (homAltWord conj (u₀ t)))) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp := (hcont.tendsto 0).comp h0
    simp only [Function.comp_def, add_zero] at hcomp
    exact hcomp
  exact ge_of_tendsto' htend fun n => heps _ (by positivity)

/-- **Abstract Periodic Dihedral Chessboard Theorem on `ZMod (2 * M)`**
(Fröhlich–Lieb, *Commun. Math. Phys.* **60** (1978), Section II.B, Theorem 2.2(1);
Fröhlich–Israel–Lieb–Simon, *Commun. Math. Phys.* **62** (1978), Section 4, Theorem 4.1, Eq. (4.3);
Biskup, *Lecture Notes in Mathematics* **1970** (2009) / `arXiv:math-ph/0610025`, Section 5.3,
Theorem 5.8):
For every `M ≥ 1` (arbitrary even circumference `2 * M`), any involution `conj : α → α`, and any
real functional `Z : (ZMod (2 * M) → α) → ℝ` invariant under unit cyclic shift `t ↦ t + 1` and
satisfying reflection nonnegativity `0 ≤ Z (reflectPosWord conj w)` and reflection Cauchy–Schwarz
`(Z w)^2 ≤ Z (reflectPosWord conj w) * Z (reflectNegWord conj w)`, every word
`w : ZMod (2 * M) → α` satisfies the real-valued periodic chessboard inequality
`|Z w| ^ (2 * M) ≤ ∏ t : ZMod (2 * M), Z (homAltWord conj (w t))` (without the additional
multilinear seminorm assertion of Fröhlich–Israel–Lieb–Simon Theorem 4.1). -/
theorem abs_chessboard_zmod_two_mul_pow_le {α : Type*} {M : ℕ} [NeZero M]
    (conj : α → α) (hconj : ∀ a, conj (conj a) = a)
    (Z : (ZMod (2 * M) → α) → ℝ)
    (hrot : ∀ w : ZMod (2 * M) → α, Z (fun t => w (t + 1)) = Z w)
    (hrefl_nn : ∀ w : ZMod (2 * M) → α, 0 ≤ Z (reflectPosWord conj w))
    (hrefl_cs : ∀ w : ZMod (2 * M) → α,
      (Z w) ^ 2 ≤ Z (reflectPosWord conj w) * Z (reflectNegWord conj w))
    (w : ZMod (2 * M) → α) :
    |Z w| ^ (2 * M) ≤ ∏ t : ZMod (2 * M), Z (homAltWord conj (w t)) := by
  let Sym := ZMod (2 * M) × Bool
  let symConj : Sym → Sym := fun s => (s.1, !s.2)
  have hsymConj : ∀ s : Sym, symConj (symConj s) = s := fun ⟨t, b⟩ => by cases b <;> rfl
  let decode : Sym → α := fun s => if s.2 then conj (w s.1) else w s.1
  have hdecode_conj : ∀ s : Sym, decode (symConj s) = conj (decode s) := fun ⟨t, b⟩ => by
    cases b <;> simp [symConj, decode, hconj]
  let Zs : (ZMod (2 * M) → Sym) → ℝ := fun u => Z (fun t => decode (u t))
  have hZs_pos : ∀ u : ZMod (2 * M) → Sym,
      (fun t => decode (reflectPosWord symConj u t)) =
        reflectPosWord conj (fun t => decode (u t)) := by
    intro u; funext t
    unfold reflectPosWord
    split_ifs <;> simp [hdecode_conj]
  have hZs_neg : ∀ u : ZMod (2 * M) → Sym,
      (fun t => decode (reflectNegWord symConj u t)) =
        reflectNegWord conj (fun t => decode (u t)) := by
    intro u; funext t
    unfold reflectNegWord
    split_ifs <;> simp [hdecode_conj]
  have hZs_hom : ∀ s : Sym,
      (fun t : ZMod (2 * M) => decode (homAltWord symConj s t)) = homAltWord conj (decode s) := by
    intro s; funext t
    unfold homAltWord
    split_ifs <;> simp [hdecode_conj]
  let u₀ : ZMod (2 * M) → Sym := fun t => (t, false)
  have : Nonempty Sym := ⟨(0, false)⟩
  have hres := chessboard_fintype_pow_le (α := Sym) (M := M) symConj hsymConj Zs
    (fun u => hrot (fun t => decode (u t)))
    (fun u => by dsimp only [Zs]; rw [hZs_pos]; exact hrefl_nn _)
    (fun u => by dsimp only [Zs]; rw [hZs_pos, hZs_neg]; exact hrefl_cs _)
    u₀
  simpa only [Zs, u₀, decode, Bool.false_eq_true, ↓reduceIte, hZs_hom] using hres

/-! ## Section 2: Site-Hyperplane Temporal-Slab Chessboard Inequality on `Lattice4DWilson` -/

private theorem wilsonExpectationC_ofReal {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (H : GaugeConfig N L → ℝ) :
    wilsonExpectationC N L β (fun U => (H U : ℂ)) = (wilsonExpectation N L β H : ℂ) := by
  rw [← integral_wilsonMeasure_complex, integral_complex_ofReal, integral_wilsonMeasure]

/-- Links belonging to temporal slab `0` (`[0, 1]` along Euclidean time axis `0`):
temporal links `(x, 0)` starting at `(x 0).val = 0`, and spatial links `(x, μ)` (`μ ≠ 0`) on time
slices `(x 0).val = 0` or `(x 0).val = 1`. -/
def IsTemporalSlabZeroLink {L : Fin 4 → ℕ} (e : Link4D L) : Prop :=
  if e.2 = 0 then (e.1 0).val = 0 else (e.1 0).val = 0 ∨ (e.1 0).val = 1

/-- Reflection partner of a temporal-slab-`0` observable `f` across the slab mid-plane `x_0 = 1/2`:
`slabReflectObs f U = f (timeShiftConfig (-1) (siteReflectConfig U))`. -/
noncomputable def slabReflectObs {N : ℕ} {L : Fin 4 → ℕ}
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  f (timeShiftConfig (-1 : ZMod (L 0)) (siteReflectConfig U))

/-- Reflection-and-translation dissemination into a width-k slab. -/
noncomputable def wilsonSiteSlabPlace {N : ℕ} {L : Fin 4 → ℕ} {M k : ℕ}
    (hL : L 0 = 2 * (M * k)) (s : ZMod (2 * M))
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (if s.val % 2 = 0 then f else wilsonBlockSlabReflect k f)
    (timeShiftConfig (wilsonBlockShift hL s) U)

/-- One-axis chessboard estimate for actual closed Wilson slabs of arbitrary width. -/
theorem wilson_siteBlockSlab_chessboard (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    {M k : ℕ} [NeZero M] (hL : L 0 = 2 * (M * k)) (hk : 0 < k) (β : ℝ)
    (f : ZMod (2 * M) → GaugeConfig N L → ℝ)
    (hf_cont : ∀ t, Continuous (f t))
    (hf_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsClosedPosHalfLink k e → U₁ e = U₂ e) → f t U₁ = f t U₂) :
    (|wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M),
        f s (timeShiftConfig (wilsonBlockShift hL s) U))| ^ (2 * M) ≤
      ∏ t : ZMod (2 * M), wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M),
        wilsonSiteSlabPlace hL s (f t) U)) ∧
    |wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M),
      wilsonSiteSlabPlace hL s (f s) U)| ^ (2 * M) ≤
      (∏ t : ZMod (2 * M), wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M),
        wilsonSiteSlabPlace hL s (f t) U)) ∧
    ∀ t : ZMod (2 * M), 0 ≤ wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M),
      wilsonSiteSlabPlace hL s (f t) U) := by
  let ecfg := wilsonBlockShift hL
  have hp : k ≤ M * k := (one_mul k).symm.le.trans (Nat.mul_le_mul_right k (NeZero.pos M))
  have hkL : k < L 0 := by omega
  let SlabSub := { g : GaugeConfig N L → ℝ //
    Continuous g ∧ ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink k e → U₁ e = U₂ e) → g U₁ = g U₂ }
  let conjS : SlabSub → SlabSub := fun g =>
    ⟨wilsonBlockSlabReflect k g.1,
      g.2.1.comp ((continuous_timeShiftConfig (-(k : ZMod (L 0)))).comp continuous_siteReflectConfig),
      wilsonBlockSlabReflect_supp hkL g.2.2⟩
  have hconjS : ∀ g : SlabSub, conjS (conjS g) = g := fun g => by
    ext1; exact wilsonBlockSlabReflect_involutive k g.1
  let Z : (ZMod (2 * M) → SlabSub) → ℝ := fun u =>
    wilsonExpectation N L β (fun U => ∏ t : ZMod (2 * M), (u t).1 (timeShiftConfig (ecfg t) U))
  let P : Finset (ZMod (2 * M)) := Finset.univ.filter fun s => s.val < M
  let Q : Finset (ZMod (2 * M)) := Finset.univ.filter fun t => ¬(t.val < M)
  let posProd (u : ZMod (2 * M) → SlabSub) (U : GaugeConfig N L) : ℝ :=
    ∏ s ∈ P, (u s).1 (timeShiftConfig (ecfg s) U)
  have hpos_cont : ∀ u : ZMod (2 * M) → SlabSub, Continuous (posProd u) := fun u =>
    continuous_finsetProd P fun s _ => (u s).2.1.comp (continuous_timeShiftConfig (ecfg s))
  have hpos_supp : ∀ (u : ZMod (2 * M) → SlabSub) (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsClosedPosHalfLink (M * k) e → U₁ e = U₂ e) →
        posProd u U₁ = posProd u U₂ := by
    intro u U₁ U₂ hEq
    refine Finset.prod_congr rfl fun s hs => ?_
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine (u s).2.2 _ _ fun e he => ?_
    rcases e with ⟨x, μ⟩
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    exact hEq _ (isClosedPosHalfLink_wilsonBlockShift hL hk hs he)
  have hfactor : ∀ (u : ZMod (2 * M) → SlabSub) (U : GaugeConfig N L),
      (∏ t : ZMod (2 * M), (u t).1 (timeShiftConfig (ecfg t) U)) =
        posProd (fun s => conjS (u (-s - 1))) (siteReflectConfig U) * posProd u U := by
    intro u U
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun t : ZMod (2 * M) => t.val < M)
      (fun t => (u t).1 (timeShiftConfig (ecfg t) U))]
    have hQ : (∏ t ∈ Q, (u t).1 (timeShiftConfig (ecfg t) U)) =
        posProd (fun s => conjS (u (-s - 1))) (siteReflectConfig U) := by
      rw [← prod_filter_lt_neg_sub_one (fun t => (u t).1 (timeShiftConfig (ecfg t) U))]
      refine Finset.prod_congr rfl fun s _ => ?_
      exact (wilsonBlockSlabReflect_timeShift hL (u (-s - 1)).1 s U).symm
    dsimp only [posProd, P, Q] at hQ ⊢
    rw [hQ, mul_comm]
  have hPos_prod : ∀ u : ZMod (2 * M) → SlabSub,
      (fun U : GaugeConfig N L =>
        ∏ t : ZMod (2 * M), (reflectPosWord conjS u t).1 (timeShiftConfig (ecfg t) U)) =
        fun U => posProd u (siteReflectConfig U) * posProd u U := by
    intro u
    funext U
    rw [hfactor (reflectPosWord conjS u) U]
    have hL : posProd (fun s => conjS (reflectPosWord conjS u (-s - 1))) (siteReflectConfig U) =
        posProd u (siteReflectConfig U) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hge : ¬((-s - 1).val < M) := fun hlt =>
        ((zmod_two_mul_neg_sub_one_lt_iff s).mp hlt) hs
      have h1 : reflectPosWord conjS u (-s - 1) = conjS (u s) := by
        unfold reflectPosWord
        simp only [hge, ↓reduceIte, show -(-s - 1) - 1 = s by ring]
      dsimp only
      rw [h1, hconjS]
    have hR : posProd (reflectPosWord conjS u) U = posProd u U := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp [reflectPosWord, hs]
    rw [hL, hR]
  have hrot : ∀ u : ZMod (2 * M) → SlabSub, Z (fun t => u (t + 1)) = Z u := by
    intro u
    dsimp only [Z]
    rw [← wilsonExpectation_timeShiftConfig β (ecfg 1)
      (fun U => ∏ t : ZMod (2 * M), (u (t + 1)).1 (timeShiftConfig (ecfg t) U))]
    congr 1; funext U
    have hpt : ∀ t : ZMod (2 * M),
        (u (t + 1)).1 (timeShiftConfig (ecfg t) (timeShiftConfig (ecfg 1) U)) =
          (u (t + 1)).1 (timeShiftConfig (ecfg (t + 1)) U) := by
      intro t
      rw [timeShiftConfig_add, show ecfg 1 + ecfg t = ecfg (t + 1) by
        rw [map_add, add_comm]]
    simp_rw [hpt]
    exact Fintype.prod_equiv (Equiv.addRight (1 : ZMod (2 * M))) _ _ (fun _ => rfl)
  have hrefl_nn : ∀ u : ZMod (2 * M) → SlabSub, 0 ≤ Z (reflectPosWord conjS u) := by
    intro u
    let F : GaugeConfig N L → ℂ := fun U => (posProd u U : ℂ)
    have hF_cont : Continuous F := Complex.continuous_ofReal.comp (hpos_cont u)
    have hF_supp : ∀ U₁ U₂, (∀ e, IsClosedPosHalfLink (M * k) e → U₁ e = U₂ e) → F U₁ = F U₂ :=
      fun U₁ U₂ hEq => congrArg Complex.ofReal (hpos_supp u U₁ U₂ hEq)
    have hposC := (wilsonExpectationC_siteReflect_pos hL β hF_cont hF_supp).2
    have hC_eq : wilsonExpectationC N L β (fun U => star (F (siteReflectConfig U)) * F U) =
        (Z (reflectPosWord conjS u) : ℂ) := by
      dsimp only [Z, F]
      rw [hPos_prod u, ← wilsonExpectationC_ofReal]
      congr 1; funext U
      simp [Complex.conj_ofReal]
    rw [hC_eq, Complex.ofReal_re] at hposC
    exact hposC
  have hrefl_cs : ∀ u : ZMod (2 * M) → SlabSub,
      (Z u) ^ 2 ≤ Z (reflectPosWord conjS u) * Z (reflectNegWord conjS u) := by
    intro u
    let uNeg : ZMod (2 * M) → SlabSub := fun s => conjS (u (-s - 1))
    let F : Unit → GaugeConfig N L → ℂ := fun _ U => (posProd uNeg U : ℂ)
    let G : Unit → GaugeConfig N L → ℂ := fun _ U => (posProd u U : ℂ)
    have hcs := wilsonExpectationC_siteReflect_cauchy_schwarz hL β F G
      (fun _ => Complex.continuous_ofReal.comp (hpos_cont uNeg))
      (fun _ => Complex.continuous_ofReal.comp (hpos_cont u))
      (fun _ U₁ U₂ hEq => congrArg Complex.ofReal (hpos_supp uNeg U₁ U₂ hEq))
      (fun _ U₁ U₂ hEq => congrArg Complex.ofReal (hpos_supp u U₁ U₂ hEq))
    simp only [Fintype.univ_punit, Finset.sum_singleton] at hcs
    have hFG : wilsonExpectationC N L β (fun U => star (F () (siteReflectConfig U)) * G () U) =
        (Z u : ℂ) := by
      dsimp only [Z, F, G, uNeg]
      have hpt : (fun U => ∏ t : ZMod (2 * M), (u t).1 (timeShiftConfig (ecfg t) U)) =
          fun U => posProd (fun s => conjS (u (-s - 1))) (siteReflectConfig U) * posProd u U :=
        funext (hfactor u)
      rw [hpt, ← wilsonExpectationC_ofReal]
      congr 1; funext U
      simp [Complex.conj_ofReal]
    have hGG : wilsonExpectationC N L β (fun U => star (G () (siteReflectConfig U)) * G () U) =
        (Z (reflectPosWord conjS u) : ℂ) := by
      dsimp only [Z, G]
      rw [hPos_prod u, ← wilsonExpectationC_ofReal]
      congr 1; funext U
      simp [Complex.conj_ofReal]
    have hFF : wilsonExpectationC N L β (fun U => star (F () (siteReflectConfig U)) * F () U) =
        (Z (reflectNegWord conjS u) : ℂ) := by
      dsimp only [Z, F]
      have hEq_prod : (fun U : GaugeConfig N L =>
          ∏ t : ZMod (2 * M), (reflectNegWord conjS u t).1 (timeShiftConfig (ecfg t) U)) =
          fun U => posProd uNeg (siteReflectConfig U) * posProd uNeg U := by
        funext U
        rw [hfactor (reflectNegWord conjS u) U]
        have hL : posProd (fun s => conjS (reflectNegWord conjS u (-s - 1)))
            (siteReflectConfig U) = posProd uNeg (siteReflectConfig U) := by
          refine Finset.prod_congr rfl fun s hs => ?_
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have hge : ¬((-s - 1).val < M) := fun hlt =>
            ((zmod_two_mul_neg_sub_one_lt_iff s).mp hlt) hs
          simp [reflectNegWord, hge, uNeg]
        have hR : posProd (reflectNegWord conjS u) U = posProd uNeg U := by
          refine Finset.prod_congr rfl fun s hs => ?_
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          simp [reflectNegWord, hs, uNeg]
        rw [hL, hR]
      rw [hEq_prod, ← wilsonExpectationC_ofReal]
      congr 1; funext U
      simp [Complex.conj_ofReal]
    rw [hFG, hFF, hGG, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.ofReal_re, Complex.ofReal_re, mul_comm (Z (reflectNegWord conjS u))] at hcs
    exact hcs
  let g (t : ZMod (2 * M)) : SlabSub := ⟨f t, hf_cont t, hf_supp t⟩
  let u (t : ZMod (2 * M)) : SlabSub := homAltWord conjS (g t) t
  have hPlace (t s : ZMod (2 * M)) (U : GaugeConfig N L) :
      (homAltWord conjS (g t) s).1 (timeShiftConfig (ecfg s) U) =
        wilsonSiteSlabPlace hL s (f t) U := by
    unfold homAltWord wilsonSiteSlabPlace
    split_ifs <;> rfl
  have hLeft : Z u = wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M),
      wilsonSiteSlabPlace hL s (f s) U) := by
    dsimp only [Z, u]
    simp_rw [hPlace]
  have hRight (t : ZMod (2 * M)) :
      Z (homAltWord conjS (g t)) = wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M),
        wilsonSiteSlabPlace hL s (f t) U) := by
    dsimp only [Z]
    simp_rw [hPlace]
  have hAlt (t : ZMod (2 * M)) : Z (homAltWord conjS (u t)) = Z (homAltWord conjS (g t)) := by
    change Z (homAltWord conjS (if t.val % 2 = 0 then g t else conjS (g t))) = _
    split_ifs
    · rfl
    · rw [← homAltWord_shift_one hconjS, hrot]
  have hRaw : Z g = wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M),
      f s (timeShiftConfig (wilsonBlockShift hL s) U)) := rfl
  refine ⟨?_, ?_, fun t => ?_⟩
  · have hh := abs_chessboard_zmod_two_mul_pow_le conjS hconjS Z hrot hrefl_nn hrefl_cs g
    simpa only [hRaw, hRight] using hh
  · have hh := abs_chessboard_zmod_two_mul_pow_le conjS hconjS Z hrot hrefl_nn hrefl_cs u
    simpa only [hLeft, hAlt, hRight] using hh
  · rw [← hRight, ← reflectPosWord_homAltWord hconjS (g t)]
    exact hrefl_nn _

/-- **Site-Hyperplane Periodic Temporal-Slab Chessboard Inequality on `Lattice4DWilson`**
(Fröhlich–Israel–Lieb–Simon, *Commun. Math. Phys.* **62** (1978), Section 4, Theorem 4.1, Eq. (4.3);
Osterwalder–Seiler, *Ann. Phys.* **110** (1978), §III):
On any 4D periodic `SU(N)` torus `L` with `L 0 = 2 * M` (`1 ≤ M`) and any real coupling `β ∈ ℝ`,
every family of continuous temporal-slab-`0` observables `f : ZMod (L 0) → GaugeConfig N L → ℝ`
satisfies
`|⟨∏ t, f_t (timeShiftConfig t U)⟩| ^ (2 * M) ≤
  ∏ t, ⟨∏ s, (if s.val % 2 = 0 then f_t else slabReflectObs f_t) (timeShiftConfig s U)⟩`. -/
theorem abs_wilsonExpectation_slabChessboard_pow_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {M : ℕ} [NeZero M] (heven : L 0 = 2 * M) (β : ℝ)
    (f : ZMod (L 0) → GaugeConfig N L → ℝ)
    (hf_cont : ∀ t, Continuous (f t))
    (hf_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsTemporalSlabZeroLink e → U₁ e = U₂ e) → f t U₁ = f t U₂) :
    |wilsonExpectation N L β
        (fun U => ∏ t : ZMod (L 0), f t (timeShiftConfig t U))| ^ (2 * M) ≤
      ∏ t : ZMod (L 0),
        wilsonExpectation N L β
          (fun U => ∏ s : ZMod (L 0),
            (if s.val % 2 = 0 then f t else slabReflectObs (f t)) (timeShiftConfig s U)) := by
  let ecfg := ZMod.ringEquivCongr heven.symm
  let hL : L 0 = 2 * (M * 1) := by simpa only [mul_one] using heven
  have hS (t : ZMod (2 * M)) :
      wilsonBlockShift hL t = ecfg t := by
    rw [← ZMod.natCast_zmod_val t, wilsonBlockShift_natCast, map_natCast, mul_one]
  have hs (t : ZMod (2 * M)) (U₁ U₂ : GaugeConfig N L)
      (hU : ∀ e : Link4D L, IsClosedPosHalfLink 1 e → U₁ e = U₂ e) :
      f (ecfg t) U₁ = f (ecfg t) U₂ := by
    refine hf_supp (ecfg t) U₁ U₂ fun e he => hU e ?_
    simp only [IsTemporalSlabZeroLink] at he
    simp only [IsClosedPosHalfLink]
    split_ifs at he ⊢ <;> omega
  have h := (wilson_siteBlockSlab_chessboard N L hL Nat.one_pos β
    (fun t => f (ecfg t)) (fun t => hf_cont (ecfg t)) hs).1
  have hLeft (U : GaugeConfig N L) :
      (∏ t : ZMod (2 * M), f (ecfg t) (timeShiftConfig (ecfg t) U)) =
        ∏ t : ZMod (L 0), f t (timeShiftConfig t U) :=
    Fintype.prod_equiv ecfg.toEquiv _ _ (fun _ => rfl)
  have hRight (t : ZMod (2 * M)) (U : GaugeConfig N L) :
      (∏ s : ZMod (2 * M), wilsonSiteSlabPlace hL s (f (ecfg t)) U) =
      ∏ r : ZMod (L 0),
        (if r.val % 2 = 0 then f (ecfg t) else slabReflectObs (f (ecfg t)))
          (timeShiftConfig r U) := by
    refine Fintype.prod_equiv ecfg.toEquiv _ _ fun s => ?_
    have hv : (ecfg.toEquiv s).val = s.val := ZMod.ringEquivCongr_val heven.symm s
    simp only [wilsonSiteSlabPlace, hS, hv]
    split_ifs
    · rfl
    · simp only [wilsonBlockSlabReflect, slabReflectObs, Nat.cast_one]
      rfl
  simp_rw [hS, hLeft, hRight] at h
  exact h.trans (le_of_eq (Fintype.prod_equiv ecfg.toEquiv _ _ (fun _ => rfl)))

/-- Homogeneous corollary of `abs_wilsonExpectation_slabChessboard_pow_le` for slab-reflection-symmetric
observables (`slabReflectObs (f t) = f t`). -/
theorem abs_wilsonExpectation_slabChessboard_symmetric_pow_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {M : ℕ} [NeZero M] (heven : L 0 = 2 * M) (β : ℝ)
    (f : ZMod (L 0) → GaugeConfig N L → ℝ)
    (hf_cont : ∀ t, Continuous (f t))
    (hf_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsTemporalSlabZeroLink e → U₁ e = U₂ e) → f t U₁ = f t U₂)
    (hf_symm : ∀ t, slabReflectObs (f t) = f t) :
    |wilsonExpectation N L β
        (fun U => ∏ t : ZMod (L 0), f t (timeShiftConfig t U))| ^ (2 * M) ≤
      ∏ t : ZMod (L 0),
        wilsonExpectation N L β
          (fun U => ∏ s : ZMod (L 0), f t (timeShiftConfig s U)) := by
  have h := abs_wilsonExpectation_slabChessboard_pow_le N L heven β f hf_cont hf_supp
  have hhom : ∀ (t s : ZMod (L 0)),
      (if s.val % 2 = 0 then f t else slabReflectObs (f t)) = f t := by
    intro t s
    split_ifs <;> simp [hf_symm t]
  simpa only [hhom] using h

/-! ## Section 3: Link-Hyperplane Spatial-Slice Chessboard Inequality on `Lattice4DWilson` -/

private theorem linkReflectConfig_involutive {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    linkReflectConfig (linkReflectConfig U) = U := by
  unfold linkReflectConfig
  rw [siteReflectConfig_timeShiftConfig, siteReflectConfig_involutive, timeShiftConfig_add,
    show (1 : ZMod (L 0)) + (-1) = 0 by ring, timeShiftConfig_zero]

private theorem wilsonExpectation_linkReflect_symm_real {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (F G : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F (linkReflectConfig U) * G U) =
      wilsonExpectation N L β (fun U => G (linkReflectConfig U) * F U) := by
  let eqLR : GaugeConfig N L ≃ᵐ GaugeConfig N L :=
    (timeShiftConfig (1 : ZMod (L 0))).trans (siteReflectMeasurableEquiv N L)
  have hmp : MeasurePreserving eqLR (configHaar N L) (configHaar N L) :=
    (measurePreserving_timeShiftConfig N L 1).trans (measurePreserving_siteReflectConfig N L)
  have hcoe : ∀ U : GaugeConfig N L, eqLR U = linkReflectConfig U := fun _ => rfl
  have hbw : ∀ U : GaugeConfig N L, boltzmannWeight β (linkReflectConfig U) = boltzmannWeight β U := by
    intro U
    unfold boltzmannWeight linkReflectConfig
    rw [wilsonAction_siteReflectConfig, wilsonAction_timeShiftConfig]
  unfold wilsonExpectation
  rw [← hmp.integral_comp' (fun U => (F (linkReflectConfig U) * G U) * boltzmannWeight β U)]
  refine congrArg (· / partitionFunction N L β) ?_
  congr 1; funext U
  dsimp only
  rw [hcoe U, linkReflectConfig_involutive, hbw U]
  ring

private theorem wilsonExpectation_linkReflect_cauchy_schwarz_real {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    {F G : GaugeConfig N L → ℝ} (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U)
    (hG_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), G (gaugeTransform g U) = G U)
    (hF_supp : ∀ U₁ U₂, (∀ e, IsLinkPosHalf M e → U₁ e = U₂ e) → F U₁ = F U₂)
    (hG_supp : ∀ U₁ U₂, (∀ e, IsLinkPosHalf M e → U₁ e = U₂ e) → G U₁ = G U₂) :
    (wilsonExpectation N L β (fun U => F (linkReflectConfig U) * G U)) ^ 2 ≤
      wilsonExpectation N L β (fun U => F (linkReflectConfig U) * F U) *
      wilsonExpectation N L β (fun U => G (linkReflectConfig U) * G U) := by
  let A := wilsonExpectation N L β (fun U => F (linkReflectConfig U) * F U)
  let B := wilsonExpectation N L β (fun U => G (linkReflectConfig U) * G U)
  let C := wilsonExpectation N L β (fun U => F (linkReflectConfig U) * G U)
  have hreal_nn : ∀ {H : GaugeConfig N L → ℝ}, Continuous H →
      (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), H (gaugeTransform g U) = H U) →
      (∀ U₁ U₂, (∀ e, IsLinkPosHalf M e → U₁ e = U₂ e) → H U₁ = H U₂) →
      0 ≤ wilsonExpectation N L β (fun U => H (linkReflectConfig U) * H U) := by
    intro H hHc hHg hHs
    have hc := (wilsonExpectationC_linkReflect_pos heven hM2 hβ
      (Complex.continuous_ofReal.comp hHc)
      (fun g U => congrArg Complex.ofReal (hHg g U))
      (fun U₁ U₂ h => congrArg Complex.ofReal (hHs U₁ U₂ h))).2
    dsimp only [Function.comp_def] at hc
    have heq : wilsonExpectationC N L β
        (fun U => star (((H (linkReflectConfig U) : ℝ) : ℂ)) * ((H U : ℝ) : ℂ)) =
        (wilsonExpectation N L β (fun U => H (linkReflectConfig U) * H U) : ℂ) := by
      rw [← wilsonExpectationC_ofReal]
      congr 1; funext U
      simp [Complex.conj_ofReal]
    rw [heq, Complex.ofReal_re] at hc
    exact hc
  have hA_nn : 0 ≤ A := hreal_nn hF_cont hF_gauge hF_supp
  have hB_nn : 0 ≤ B := hreal_nn hG_cont hG_gauge hG_supp
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    let H : GaugeConfig N L → ℝ := fun U => F U - t * G U
    have hH_cont : Continuous H := hF_cont.sub (continuous_const.mul hG_cont)
    have hH_nn : 0 ≤ wilsonExpectation N L β (fun U => H (linkReflectConfig U) * H U) :=
      @hreal_nn H hH_cont
        (fun g U => by
          show F (gaugeTransform g U) - t * G (gaugeTransform g U) = F U - t * G U
          rw [hF_gauge g U, hG_gauge g U])
        (fun U₁ U₂ h => by
          show F U₁ - t * G U₁ = F U₂ - t * G U₂
          rw [hF_supp U₁ U₂ h, hG_supp U₁ U₂ h])
    have hexp : wilsonExpectation N L β (fun U => H (linkReflectConfig U) * H U) =
        A - 2 * t * C + t ^ 2 * B := by
      simp only [← integral_wilsonMeasure] at A B C ⊢
      let qFF : GaugeConfig N L → ℝ := fun U => F (linkReflectConfig U) * F U
      let qFG : GaugeConfig N L → ℝ := fun U => F (linkReflectConfig U) * G U
      let qGF : GaugeConfig N L → ℝ := fun U => G (linkReflectConfig U) * F U
      let qGG : GaugeConfig N L → ℝ := fun U => G (linkReflectConfig U) * G U
      have hintFF : Integrable qFF (wilsonMeasure N L β) :=
        ((hF_cont.comp continuous_linkReflectConfig).mul hF_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintFG : Integrable qFG (wilsonMeasure N L β) :=
        ((hF_cont.comp continuous_linkReflectConfig).mul hG_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintGF : Integrable qGF (wilsonMeasure N L β) :=
        ((hG_cont.comp continuous_linkReflectConfig).mul hF_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintGG : Integrable qGG (wilsonMeasure N L β) :=
        ((hG_cont.comp continuous_linkReflectConfig).mul hG_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt : ∀ U : GaugeConfig N L, H (linkReflectConfig U) * H U =
          ((qFF U - t * qFG U) - t * qGF U) + t ^ 2 * qGG U := fun U => by
        dsimp only [H, qFF, qFG, qGF, qGG]; ring
      change (∫ U, H (linkReflectConfig U) * H U ∂(wilsonMeasure N L β)) =
        A - 2 * t * C + t ^ 2 * B
      simp_rw [hpt]
      have h1 : (∫ U, ((qFF U - t * qFG U) - t * qGF U) + t ^ 2 * qGG U ∂(wilsonMeasure N L β)) =
          (∫ U, (qFF U - t * qFG U) - t * qGF U ∂(wilsonMeasure N L β)) +
            t ^ 2 * ∫ U, qGG U ∂(wilsonMeasure N L β) := by
        rw [integral_add (f := fun U => (qFF U - t * qFG U) - t * qGF U)
              (g := fun U => t ^ 2 * qGG U)
              ((hintFF.sub (hintFG.const_mul t)).sub (hintGF.const_mul t))
              (hintGG.const_mul (t ^ 2)),
            integral_const_mul]
      have h2 : (∫ U, (qFF U - t * qFG U) - t * qGF U ∂(wilsonMeasure N L β)) =
          (∫ U, qFF U - t * qFG U ∂(wilsonMeasure N L β)) -
            t * ∫ U, qGF U ∂(wilsonMeasure N L β) := by
        rw [integral_sub (f := fun U => qFF U - t * qFG U) (g := fun U => t * qGF U)
              (hintFF.sub (hintFG.const_mul t)) (hintGF.const_mul t),
            integral_const_mul]
      have h3 : (∫ U, qFF U - t * qFG U ∂(wilsonMeasure N L β)) =
          (∫ U, qFF U ∂(wilsonMeasure N L β)) - t * ∫ U, qFG U ∂(wilsonMeasure N L β) := by
        rw [integral_sub (f := qFF) (g := fun U => t * qFG U) hintFF (hintFG.const_mul t),
            integral_const_mul]
      rw [h1, h2, h3]
      have hsym : (∫ U, qGF U ∂(wilsonMeasure N L β)) =
          ∫ U, qFG U ∂(wilsonMeasure N L β) := by
        dsimp only [qGF, qFG]
        rw [integral_wilsonMeasure, integral_wilsonMeasure,
          wilsonExpectation_linkReflect_symm_real]
      rw [hsym]
      dsimp only [A, B, C, qFF, qFG, qGG]
      simp only [integral_wilsonMeasure]
      ring
    rwa [hexp] at hH_nn
  change C ^ 2 ≤ A * B
  by_cases hC : C = 0
  · rw [hC, sq, mul_zero]; exact mul_nonneg hA_nn hB_nn
  · by_cases hB0 : B = 0
    · exfalso
      have hq := hquad ((A + 1) / (2 * C))
      rw [hB0, mul_zero, add_zero] at hq
      have hcancel : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hC]
      linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hq := hquad (C / B)
      have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hB_pos)
      rw [mul_zero] at hmul
      have hsimp : B * (A - 2 * (C / B) * C + (C / B) ^ 2 * B) = A * B - C ^ 2 := by
        field_simp [ne_of_gt hB_pos]; ring
      linarith

/-- Spatial links lying strictly on Euclidean time slice `x_0 = 0` (`e.2 ≠ 0 ∧ e.1 0 = 0`). -/
def IsSpatialSliceZeroLink {L : Fin 4 → ℕ} (e : Link4D L) : Prop :=
  e.2 ≠ 0 ∧ e.1 0 = 0

/-- **Link-Hyperplane Periodic Spatial-Slice Chessboard Inequality on `Lattice4DWilson`**
(Fröhlich–Israel–Lieb–Simon, *Commun. Math. Phys.* **62** (1978), Section 4, Theorem 4.1, Eq. (4.3);
Osterwalder–Seiler, *Ann. Phys.* **110** (1978), §III):
On any 4D periodic `SU(N)` torus `L` with `L 0 = 2 * M` (`2 ≤ M`) and ferromagnetic coupling
`0 ≤ β`, every family of continuous gauge-invariant spatial-slice-`0` observables
`g : ZMod (L 0) → GaugeConfig N L → ℝ` satisfies the homogeneous chessboard inequality
`|⟨∏ t, g_t (timeShiftConfig t U)⟩| ^ (2 * M) ≤
  ∏ t, ⟨∏ s, g_t (timeShiftConfig s U)⟩`. -/
theorem abs_wilsonExpectation_spatialSliceChessboard_pow_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    (g : ZMod (L 0) → GaugeConfig N L → ℝ)
    (hg_cont : ∀ t, Continuous (g t))
    (hg_gauge : ∀ t (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      g t (gaugeTransform γ U) = g t U)
    (hg_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsSpatialSliceZeroLink e → U₁ e = U₂ e) → g t U₁ = g t U₂) :
    |wilsonExpectation N L β
        (fun U => ∏ t : ZMod (L 0), g t (timeShiftConfig t U))| ^ (2 * M) ≤
      ∏ t : ZMod (L 0),
        wilsonExpectation N L β
          (fun U => ∏ s : ZMod (L 0), g t (timeShiftConfig s U)) := by
  have : NeZero M := ⟨by omega⟩
  let ecfg := ZMod.ringEquivCongr heven.symm
  let SliceSub := { h : GaugeConfig N L → ℝ //
    Continuous h ∧
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U) ∧
    ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsSpatialSliceZeroLink e → U₁ e = U₂ e) → h U₁ = h U₂ }
  let Z : (ZMod (2 * M) → SliceSub) → ℝ := fun u =>
    wilsonExpectation N L β
      (fun U => ∏ t : ZMod (2 * M), (u t).1 (timeShiftConfig (ecfg (t + 1)) U))
  let P : Finset (ZMod (2 * M)) := Finset.univ.filter fun s => s.val < M
  let Q : Finset (ZMod (2 * M)) := Finset.univ.filter fun t => ¬(t.val < M)
  let posProd (u : ZMod (2 * M) → SliceSub) (U : GaugeConfig N L) : ℝ :=
    ∏ s ∈ P, (u s).1 (timeShiftConfig (ecfg (s + 1)) U)
  have hpos_cont : ∀ u : ZMod (2 * M) → SliceSub, Continuous (posProd u) := fun u =>
    continuous_finsetProd P fun s _ => (u s).2.1.comp (continuous_timeShiftConfig (ecfg (s + 1)))
  have hpos_gauge : ∀ (u : ZMod (2 * M) → SliceSub) (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      posProd u (gaugeTransform γ U) = posProd u U := by
    intro u γ U
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [timeShiftConfig_gaugeTransform, (u s).2.2.1]
  have hpos_supp : ∀ (u : ZMod (2 * M) → SliceSub) (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → posProd u U₁ = posProd u U₂ := by
    intro u U₁ U₂ hEq
    refine Finset.prod_congr rfl fun s hs => ?_
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine (u s).2.2.2 _ _ fun e he => ?_
    rcases e with ⟨x, μ⟩
    rcases he with ⟨hμ, hx0⟩
    dsimp only at hμ hx0
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine hEq _ ?_
    simp only [IsLinkPosHalf, hμ, ↓reduceIte, timeShiftSite, Function.update_self, hx0, zero_add]
    have hval1 : (ecfg (s + 1)).val = (s + 1).val := ZMod.ringEquivCongr_val heven.symm (s + 1)
    have hcast : s + 1 = (((s.val + 1 : ℕ) : ZMod (2 * M))) := by simp
    have hval2 : (s + 1).val = s.val + 1 := by
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    change 1 ≤ (ecfg (s + 1)).val ∧ (ecfg (s + 1)).val ≤ M
    omega
  have hlink_shift : ∀ (h : SliceSub) (s : ZMod (2 * M)) (U : GaugeConfig N L),
      h.1 (timeShiftConfig (ecfg (s + 1)) (linkReflectConfig U)) =
        h.1 (timeShiftConfig (ecfg ((-s - 1) + 1)) U) := by
    intro h s U
    refine h.2.2.2 _ _ fun e he => ?_
    rcases e with ⟨x, μ⟩
    rcases he with ⟨hμ, hx0⟩
    dsimp only at hμ hx0
    rw [timeShiftConfig_apply, timeShiftConfig_apply, linkReflectConfig_apply]
    simp only [hμ, ↓reduceIte, linkReflectPartner]
    apply congrArg U
    refine Prod.ext ?_ rfl
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [linkReflectSite, timeShiftSite, siteReflect, Function.update_self, hx0]
      rw [show -s - 1 + 1 = -s by ring, map_add, map_neg, map_one]
      ring
    · simp [linkReflectSite, timeShiftSite, siteReflect, Function.update_of_ne hν]
  have hfactor : ∀ (u : ZMod (2 * M) → SliceSub) (U : GaugeConfig N L),
      (∏ t : ZMod (2 * M), (u t).1 (timeShiftConfig (ecfg (t + 1)) U)) =
        posProd (fun s => u (-s - 1)) (linkReflectConfig U) * posProd u U := by
    intro u U
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun t : ZMod (2 * M) => t.val < M)
      (fun t => (u t).1 (timeShiftConfig (ecfg (t + 1)) U))]
    have hQ : (∏ t ∈ Q, (u t).1 (timeShiftConfig (ecfg (t + 1)) U)) =
        posProd (fun s => u (-s - 1)) (linkReflectConfig U) := by
      rw [← prod_filter_lt_neg_sub_one (fun t => (u t).1 (timeShiftConfig (ecfg (t + 1)) U))]
      refine Finset.prod_congr rfl fun s _ => ?_
      exact (hlink_shift (u (-s - 1)) s U).symm
    dsimp only [posProd, P, Q] at hQ ⊢
    rw [hQ, mul_comm]
  have hrot : ∀ u : ZMod (2 * M) → SliceSub, Z (fun t => u (t + 1)) = Z u := by
    intro u
    dsimp only [Z]
    rw [← wilsonExpectation_timeShiftConfig β (ecfg 1)
      (fun U => ∏ t : ZMod (2 * M), (u (t + 1)).1 (timeShiftConfig (ecfg (t + 1)) U))]
    congr 1; funext U
    have hpt : ∀ t : ZMod (2 * M),
        (u (t + 1)).1 (timeShiftConfig (ecfg (t + 1)) (timeShiftConfig (ecfg 1) U)) =
          (u (t + 1)).1 (timeShiftConfig (ecfg ((t + 1) + 1)) U) := by
      intro t
      rw [timeShiftConfig_add, show ecfg 1 + ecfg (t + 1) = ecfg ((t + 1) + 1) by
        rw [map_add, map_add, map_add]; ring]
    simp_rw [hpt]
    exact Fintype.prod_equiv (Equiv.addRight (1 : ZMod (2 * M))) _ _ (fun _ => rfl)
  have hPos_eq : ∀ (u : ZMod (2 * M) → SliceSub) (U : GaugeConfig N L),
      (∏ t : ZMod (2 * M), (reflectPosWord id u t).1 (timeShiftConfig (ecfg (t + 1)) U)) =
        posProd u (linkReflectConfig U) * posProd u U := by
    intro u U
    rw [hfactor (reflectPosWord id u) U]
    have hL : posProd (fun s => reflectPosWord id u (-s - 1)) (linkReflectConfig U) =
        posProd u (linkReflectConfig U) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hge : ¬((-s - 1).val < M) := fun hlt =>
        ((zmod_two_mul_neg_sub_one_lt_iff s).mp hlt) hs
      have h1 : reflectPosWord id u (-s - 1) = u s := by
        unfold reflectPosWord
        simp only [hge, ↓reduceIte, id_eq, show -(-s - 1) - 1 = s by ring]
      dsimp only
      rw [h1]
    have hR : posProd (reflectPosWord id u) U = posProd u U := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp [reflectPosWord, hs]
    rw [hL, hR]
  have hNeg_eq : ∀ (u : ZMod (2 * M) → SliceSub) (U : GaugeConfig N L),
      (∏ t : ZMod (2 * M), (reflectNegWord id u t).1 (timeShiftConfig (ecfg (t + 1)) U)) =
        posProd (fun s => u (-s - 1)) (linkReflectConfig U) *
          posProd (fun s => u (-s - 1)) U := by
    intro u U
    rw [hfactor (reflectNegWord id u) U]
    have hL : posProd (fun s => reflectNegWord id u (-s - 1)) (linkReflectConfig U) =
        posProd (fun s => u (-s - 1)) (linkReflectConfig U) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hge : ¬((-s - 1).val < M) := fun hlt =>
        ((zmod_two_mul_neg_sub_one_lt_iff s).mp hlt) hs
      simp [reflectNegWord, hge]
    have hR : posProd (reflectNegWord id u) U = posProd (fun s => u (-s - 1)) U := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp [reflectNegWord, hs]
    rw [hL, hR]
  have hrefl_nn : ∀ u : ZMod (2 * M) → SliceSub, 0 ≤ Z (reflectPosWord id u) := by
    intro u
    dsimp only [Z]
    simp_rw [hPos_eq u]
    have hc := (wilsonExpectationC_linkReflect_pos heven hM2 hβ
      (Complex.continuous_ofReal.comp (hpos_cont u))
      (fun γ U => congrArg Complex.ofReal (hpos_gauge u γ U))
      (fun U₁ U₂ h => congrArg Complex.ofReal (hpos_supp u U₁ U₂ h))).2
    dsimp only [Function.comp_def] at hc
    have heq : wilsonExpectationC N L β
        (fun U => star (((posProd u (linkReflectConfig U) : ℝ) : ℂ)) *
          ((posProd u U : ℝ) : ℂ)) =
        (wilsonExpectation N L β (fun U => posProd u (linkReflectConfig U) * posProd u U) : ℂ) := by
      rw [← wilsonExpectationC_ofReal]
      congr 1; funext U
      simp [Complex.conj_ofReal]
    rw [heq, Complex.ofReal_re] at hc
    exact hc
  have hrefl_cs : ∀ u : ZMod (2 * M) → SliceSub,
      (Z u) ^ 2 ≤ Z (reflectPosWord id u) * Z (reflectNegWord id u) := by
    intro u
    let uNeg : ZMod (2 * M) → SliceSub := fun s => u (-s - 1)
    have hcs := wilsonExpectation_linkReflect_cauchy_schwarz_real heven hM2 hβ
      (hpos_cont uNeg) (hpos_cont u) (hpos_gauge uNeg) (hpos_gauge u)
      (hpos_supp uNeg) (hpos_supp u)
    dsimp only [Z]
    simp_rw [hfactor u, hPos_eq u, hNeg_eq u]
    linarith
  let u₀ : ZMod (2 * M) → SliceSub := fun t =>
    ⟨g (ecfg (t + 1)), hg_cont (ecfg (t + 1)), hg_gauge (ecfg (t + 1)), hg_supp (ecfg (t + 1))⟩
  have hmain := abs_chessboard_zmod_two_mul_pow_le (id : SliceSub → SliceSub) (fun _ => rfl)
    Z hrot hrefl_nn hrefl_cs u₀
  have hhom_id : ∀ (a : SliceSub) (s : ZMod (2 * M)), homAltWord id a s = a := by
    intro a s; unfold homAltWord; split_ifs <;> rfl
  simp only [Z, hhom_id] at hmain
  let hEqv : ZMod (2 * M) ≃ ZMod (L 0) :=
    (Equiv.addRight (1 : ZMod (2 * M))).trans ecfg.toEquiv
  have hL_reindex : (fun U : GaugeConfig N L =>
      ∏ t : ZMod (2 * M), (u₀ t).1 (timeShiftConfig (ecfg (t + 1)) U)) =
      fun U => ∏ τ : ZMod (L 0), g τ (timeShiftConfig τ U) := by
    funext U
    exact Fintype.prod_equiv hEqv
      (fun t => (u₀ t).1 (timeShiftConfig (ecfg (t + 1)) U))
      (fun τ => g τ (timeShiftConfig τ U))
      (fun _ => rfl)
  have hR_inner : ∀ (h : GaugeConfig N L → ℝ) (U : GaugeConfig N L),
      (∏ s : ZMod (2 * M), h (timeShiftConfig (ecfg (s + 1)) U)) =
        ∏ σ : ZMod (L 0), h (timeShiftConfig σ U) := fun h U =>
    Fintype.prod_equiv hEqv
      (fun s => h (timeShiftConfig (ecfg (s + 1)) U))
      (fun σ => h (timeShiftConfig σ U))
      (fun _ => rfl)
  simp_rw [hL_reindex, hR_inner] at hmain
  have hR_outer : (∏ t : ZMod (2 * M),
      wilsonExpectation N L β
        (fun U => ∏ σ : ZMod (L 0), (u₀ t).1 (timeShiftConfig σ U))) =
      ∏ τ : ZMod (L 0),
        wilsonExpectation N L β
          (fun U => ∏ σ : ZMod (L 0), g τ (timeShiftConfig σ U)) :=
    Fintype.prod_equiv hEqv
      (fun t => wilsonExpectation N L β
        (fun U => ∏ σ : ZMod (L 0), (u₀ t).1 (timeShiftConfig σ U)))
      (fun τ => wilsonExpectation N L β
        (fun U => ∏ σ : ZMod (L 0), g τ (timeShiftConfig σ U)))
      (fun _ => rfl)
  rwa [hR_outer] at hmain

/-! ## Section 4: Temporal-Plaquette Symmetry and Multi-Slab Peierls Large-Field Bounds -/

/-- Oriented temporal plaquettes `(x, 0, ν)` (`0 < ν`) anchored on Euclidean time slice `x_0 = t`. -/
def temporalSlabPlaquetteSet (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (t : ZMod (L 0)) :
    Finset (Plaquette4D L) :=
  Finset.univ.filter fun p => p.1.2.1 = 0 ∧ p.1.1 0 = t

/-- Total normalized temporal-plaquette defect sum in temporal slab `t`:
`∑_{p ∈ temporalSlabPlaquetteSet L t} (1 - Re Tr(U_p) / N)`. -/
noncomputable def temporalSlabDefect {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (t : ZMod (L 0)) (U : GaugeConfig N L) : ℝ :=
  ∑ p ∈ temporalSlabPlaquetteSet L t, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

private theorem continuous_temporalSlabDefect {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (t : ZMod (L 0)) : Continuous (temporalSlabDefect (N := N) (L := L) t) := by
  unfold temporalSlabDefect
  refine continuous_finsetSum _ fun p _ => ?_
  have htr : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) := by
    have hsum : (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) =
        fun U => ∑ i : Fin N, (((plaquetteHolonomy U p).1 i i).re) := by
      funext U; simp [Matrix.trace]
    rw [hsum]
    refine continuous_finsetSum _ fun i _ => ?_
    have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
      exact (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp
      (hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)))
  exact continuous_const.sub (htr.div_const _)

private theorem temporalSlabDefect_eq_timeShift_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (t : ZMod (L 0)) (U : GaugeConfig N L) :
    temporalSlabDefect (N := N) t U = temporalSlabDefect 0 (timeShiftConfig t U) := by
  unfold temporalSlabDefect
  refine Finset.sum_bij (fun p _ => ⟨(timeShiftSite (-t) p.1.1, p.1.2), p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [temporalSlabPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    simp [timeShiftSite, hp.2]
  · intro p₁ _ p₂ _ heq
    ext1
    have h1 := congrArg Subtype.val heq
    simp only [Prod.mk.injEq] at h1
    refine Prod.ext ?_ h1.2
    have hs := congrArg (timeShiftSite t) h1.1
    simpa [timeShiftSite_add, timeShiftSite_zero] using hs
  · intro q hq
    simp only [temporalSlabPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨⟨(timeShiftSite t q.1.1, q.1.2), q.2⟩, ?_, ?_⟩
    · refine ⟨hq.1, ?_⟩
      simp [timeShiftSite, hq.2]
    · ext1; simp [timeShiftSite_add, timeShiftSite_zero]
  · intro p _
    congr 2
    unfold plaquetteHolonomy
    simp only [timeShiftConfig_apply, timeShiftSite_shiftSite, timeShiftSite_add,
      add_neg_cancel, timeShiftSite_zero]

private theorem temporalSlabDefect_zero_supp {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} [NeZero M] (heven : L 0 = 2 * M) :
    ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsTemporalSlabZeroLink e → U₁ e = U₂ e) →
        temporalSlabDefect (N := N) 0 U₁ = temporalSlabDefect (N := N) 0 U₂ := by
  have hM_pos : 0 < M := NeZero.pos M
  intro U₁ U₂ hEq
  unfold temporalSlabDefect
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [temporalSlabPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  dsimp only at hp hlt
  rcases hp with ⟨rfl, hx0⟩
  have hν : ν ≠ 0 := ne_of_gt hlt
  have hval0 : (x 0).val = 0 := by rw [hx0, ZMod.val_zero]
  have he1 : IsTemporalSlabZeroLink (x, (0 : Fin 4)) := by
    simp [IsTemporalSlabZeroLink, hval0]
  have he2 : IsTemporalSlabZeroLink (shiftSite x 0, ν) := by
    simp only [IsTemporalSlabZeroLink, hν, ↓reduceIte]
    right
    have hs1 : (shiftSite x 0) 0 = ((1 : ℕ) : ZMod (L 0)) := by
      simp [shiftSite, hx0]
    rw [hs1, ZMod.val_natCast_of_lt (by omega)]
  have he3 : IsTemporalSlabZeroLink (shiftSite x ν, (0 : Fin 4)) := by
    simp [IsTemporalSlabZeroLink, shiftSite, Function.update_of_ne (Ne.symm hν), hval0]
  have he4 : IsTemporalSlabZeroLink (x, ν) := by
    simp [IsTemporalSlabZeroLink, hν, hval0]
  congr 2
  unfold plaquetteHolonomy
  dsimp only
  rw [hEq _ he1, hEq _ he2, hEq _ he3, hEq _ he4]

private theorem slabReflectObs_temporalSlabDefect_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    slabReflectObs (temporalSlabDefect (N := N) (L := L) 0) = temporalSlabDefect 0 := by
  funext U
  unfold slabReflectObs temporalSlabDefect
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [temporalSlabPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  dsimp only at hp hlt
  rcases hp with ⟨rfl, hx0⟩
  let q : Plaquette4D L := ⟨(timeShiftSite (-1 : ZMod (L 0)) x, (0, ν)), hlt⟩
  have hshift : plaquetteHolonomy (timeShiftConfig (-1 : ZMod (L 0)) (siteReflectConfig U))
      ⟨(x, (0, ν)), hlt⟩ = plaquetteHolonomy (siteReflectConfig U) q := by
    unfold plaquetteHolonomy
    simp only [q, timeShiftConfig_apply, timeShiftSite_shiftSite]
  have href : reflectPlaquette q = ⟨(x, (0, ν)), hlt⟩ := by
    ext1
    simp only [reflectPlaquette, q, ↓reduceIte, Prod.mk.injEq, and_true]
    ext τ
    by_cases hτ : τ = 0
    · subst hτ
      simp only [siteReflectShift, timeShiftSite, Function.update_self, hx0]
      ring
    · simp [siteReflectShift, timeShiftSite, Function.update_of_ne hτ]
  rw [hshift, plaquetteHolonomy_siteReflectConfig_re_trace, href]

private theorem mul_sum_temporalSlabDefect_le_wilsonAction
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig N L) :
    β * (∑ t : ZMod (L 0), temporalSlabDefect (N := N) t U) ≤ wilsonAction β U := by
  unfold wilsonAction
  refine mul_le_mul_of_nonneg_left ?_ hβ
  have hdisj : (Finset.univ.biUnion (temporalSlabPlaquetteSet L)) =
      Finset.univ.filter (fun p : Plaquette4D L => p.1.2.1 = 0) := by
    ext p
    simp [temporalSlabPlaquetteSet]
  have hpw : (↑(Finset.univ : Finset (ZMod (L 0))) : Set (ZMod (L 0))).PairwiseDisjoint
      (temporalSlabPlaquetteSet L) := by
    intro t₁ _ t₂ _ hne
    change Disjoint (temporalSlabPlaquetteSet L t₁) (temporalSlabPlaquetteSet L t₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [temporalSlabPlaquetteSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hsum_eq : (∑ t : ZMod (L 0), temporalSlabDefect (N := N) t U) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p.1.2.1 = 0),
        (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
    unfold temporalSlabDefect
    rw [← Finset.sum_biUnion hpw, hdisj]
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => plaquetteDefect_nonneg hN U p)

/-- **Multi-Slab Peierls Large-Field Exponential Moment Bound via Chessboard Reflection**
(Fröhlich–Israel–Lieb–Simon, *Commun. Math. Phys.* **62** (1978), Section 4; J. Glimm and A. Jaffe,
*Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987, Section 10.6):
For `1 ≤ N`, `0 ≤ β`, `L 0 = 2 * M` (`1 ≤ M`), and any subset `S : Finset (ZMod (L 0))` of temporal
slabs,
`(⟨∏ t ∈ S, exp (β * temporalSlabDefect t U)⟩_{N, L, β}) ^ (2 * M) ≤
  (partitionFunction N L β)⁻¹ ^ S.card`. -/
theorem wilsonExpectation_prod_exp_temporalSlabDefect_pow_le
    {N : ℕ} (hN : 1 ≤ N) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {M : ℕ} [NeZero M] (heven : L 0 = 2 * M) {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (ZMod (L 0))) :
    (wilsonExpectation N L β
        (fun U => ∏ t ∈ S, Real.exp (β * temporalSlabDefect t U))) ^ (2 * M) ≤
      (partitionFunction N L β)⁻¹ ^ S.card := by
  let f₀ : GaugeConfig N L → ℝ := fun U => Real.exp (β * temporalSlabDefect 0 U)
  let f : ZMod (L 0) → GaugeConfig N L → ℝ := fun t =>
    if t ∈ S then f₀ else fun _ => 1
  have hf_cont : ∀ t, Continuous (f t) := by
    intro t; dsimp only [f]
    split_ifs
    · exact Real.continuous_exp.comp (continuous_const.mul (continuous_temporalSlabDefect 0))
    · exact continuous_const
  have hf_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsTemporalSlabZeroLink e → U₁ e = U₂ e) → f t U₁ = f t U₂ := by
    intro t U₁ U₂ hEq; dsimp only [f]
    split_ifs
    · dsimp only [f₀]; rw [temporalSlabDefect_zero_supp heven U₁ U₂ hEq]
    · rfl
  have hf_symm : ∀ t, slabReflectObs (f t) = f t := by
    intro t; dsimp only [f]
    split_ifs
    · funext U
      change Real.exp (β * slabReflectObs (temporalSlabDefect 0) U) =
        Real.exp (β * temporalSlabDefect 0 U)
      rw [slabReflectObs_temporalSlabDefect_zero]
    · rfl
  have hcb := abs_wilsonExpectation_slabChessboard_symmetric_pow_le N L heven β f
    hf_cont hf_supp hf_symm
  have hLHS_fn : (fun U : GaugeConfig N L =>
      ∏ t : ZMod (L 0), f t (timeShiftConfig t U)) =
      fun U => ∏ τ ∈ S, Real.exp (β * temporalSlabDefect τ U) := by
    funext U
    have h1 : (∏ t : ZMod (L 0), f t (timeShiftConfig t U)) =
        ∏ τ : ZMod (L 0), (if τ ∈ S then Real.exp (β * temporalSlabDefect τ U) else 1) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      dsimp only [f, f₀]
      split_ifs
      · rw [temporalSlabDefect_eq_timeShift_zero t U]
      · rfl
    rw [h1, ← Finset.prod_filter]
    congr 1; ext τ; simp
  have hexp_nn : 0 ≤ wilsonExpectation N L β
      (fun U => ∏ τ ∈ S, Real.exp (β * temporalSlabDefect τ U)) := by
    rw [← integral_wilsonMeasure]
    exact integral_nonneg fun U => Finset.prod_nonneg fun τ _ => le_of_lt (Real.exp_pos _)
  rw [hLHS_fn, abs_of_nonneg hexp_nn] at hcb
  have hhom_f₀ : wilsonExpectation N L β
      (fun U => ∏ s : ZMod (L 0), f₀ (timeShiftConfig s U)) ≤
      (partitionFunction N L β)⁻¹ := by
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    have hprod_le : ∀ U : GaugeConfig N L,
        (∏ s : ZMod (L 0), f₀ (timeShiftConfig s U)) * boltzmannWeight β U ≤ 1 := by
      intro U
      have hpeq : (∏ s : ZMod (L 0), f₀ (timeShiftConfig s U)) =
          Real.exp (β * ∑ τ : ZMod (L 0), temporalSlabDefect τ U) := by
        have hbij : (∏ s : ZMod (L 0), f₀ (timeShiftConfig s U)) =
            ∏ τ : ZMod (L 0), Real.exp (β * temporalSlabDefect τ U) :=
          Finset.prod_congr rfl fun s _ => by
            dsimp only [f₀]; rw [temporalSlabDefect_eq_timeShift_zero s U]
        rw [hbij, ← Real.exp_sum, Finset.mul_sum]
      rw [hpeq]
      unfold boltzmannWeight
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by
        have := mul_sum_temporalSlabDefect_le_wilsonAction hN hβ U
        linarith)
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos) |>.trans
      (by rw [one_div])
    have hint_lhs : Integrable
        (fun U : GaugeConfig N L =>
          (∏ s : ZMod (L 0), f₀ (timeShiftConfig s U)) * boltzmannWeight β U)
        (configHaar N L) :=
      ((continuous_finsetProd Finset.univ fun s _ =>
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_temporalSlabDefect 0))).comp
          (continuous_timeShiftConfig s)).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1_int : (∫ _U : GaugeConfig N L, (1 : ℝ) ∂(configHaar N L)) = 1 := by
      simp [Measure.real, measure_univ]
    rw [← h1_int]
    exact integral_mono hint_lhs (integrable_const 1) hprod_le
  have hhom_one : wilsonExpectation N L β (fun _U => ∏ _s : ZMod (L 0), (1 : ℝ)) = 1 := by
    simp only [Finset.prod_const_one, ← integral_wilsonMeasure, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  refine hcb.trans ?_
  have hRHS : (∏ t : ZMod (L 0),
      wilsonExpectation N L β
        (fun U => ∏ s : ZMod (L 0), f t (timeShiftConfig s U))) ≤
      ∏ t : ZMod (L 0),
        (if t ∈ S then (partitionFunction N L β)⁻¹ else 1) := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro t _
      rw [← integral_wilsonMeasure]
      refine integral_nonneg fun U => Finset.prod_nonneg fun s _ => ?_
      dsimp only [f]
      split_ifs
      · exact le_of_lt (Real.exp_pos _)
      · norm_num
    · intro t _
      dsimp only [f]
      split_ifs
      · exact hhom_f₀
      · rw [hhom_one]
  refine hRHS.trans (le_of_eq ?_)
  rw [← Finset.prod_filter]
  have hfilt : Finset.univ.filter (fun τ : ZMod (L 0) => τ ∈ S) = S := by ext τ; simp
  rw [hfilt, Finset.prod_const]

/-- **Multi-Slab Large-Field `wilsonMeasure` Probability Bound**:
For `1 ≤ N`, `0 ≤ β`, `L 0 = 2 * M` (`1 ≤ M`), any threshold `δ : ℝ`, and any subset
`S : Finset (ZMod (L 0))` of temporal slabs,
`((wilsonMeasure N L β).real { U | ∀ t ∈ S, δ ≤ temporalSlabDefect t U }) ^ (2 * M) ≤
  (exp (- (β * δ))) ^ (2 * M * S.card) * (partitionFunction N L β)⁻¹ ^ S.card`. -/
theorem wilsonMeasure_forall_temporalSlabDefect_ge_pow_le
    {N : ℕ} (hN : 1 ≤ N) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {M : ℕ} [NeZero M] (heven : L 0 = 2 * M) {β : ℝ} (hβ : 0 ≤ β)
    (δ : ℝ) (S : Finset (ZMod (L 0))) :
    ((wilsonMeasure N L β).real
        { U : GaugeConfig N L | ∀ t ∈ S, δ ≤ temporalSlabDefect t U }) ^ (2 * M) ≤
      (Real.exp (- (β * δ))) ^ (2 * M * S.card) * (partitionFunction N L β)⁻¹ ^ S.card := by
  let Ev : Set (GaugeConfig N L) :=
    { U : GaugeConfig N L | ∀ t ∈ S, δ ≤ temporalSlabDefect t U }
  let c : ℝ := Real.exp ((S.card : ℝ) * (β * δ))
  have hc_pos : 0 < c := Real.exp_pos _
  let G : GaugeConfig N L → ℝ := fun U => ∏ t ∈ S, Real.exp (β * temporalSlabDefect t U)
  have hG_int : Integrable G (wilsonMeasure N L β) :=
    (continuous_finsetProd S fun t _ =>
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_temporalSlabDefect t))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hEv_meas : MeasurableSet Ev := by
    have heq : Ev = ⋂ t ∈ S, { U : GaugeConfig N L | δ ≤ temporalSlabDefect t U } := by
      ext U; simp [Ev]
    rw [heq]
    exact Finset.measurableSet_biInter S fun t _ =>
      (isClosed_le continuous_const (continuous_temporalSlabDefect t)).measurableSet
  have hmarkov_pt : ∀ U : GaugeConfig N L, Ev.indicator (fun _ => c) U ≤ G U := by
    intro U
    by_cases hU : U ∈ Ev
    · rw [Set.indicator_of_mem hU]
      dsimp only [c, G]
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hsum : (S.card : ℝ) * (β * δ) = ∑ _t ∈ S, (β * δ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hU t ht) hβ
    · rw [Set.indicator_of_notMem hU]
      exact Finset.prod_nonneg fun t _ => le_of_lt (Real.exp_pos _)
  have hind_int : Integrable (Ev.indicator fun _ => c) (wilsonMeasure N L β) :=
    (integrable_const c).indicator hEv_meas
  have hint_le : c * (wilsonMeasure N L β).real Ev ≤ wilsonExpectation N L β G := by
    have hind_eq : (∫ U, Ev.indicator (fun _ => c) U ∂(wilsonMeasure N L β)) =
        c * (wilsonMeasure N L β).real Ev := by
      rw [integral_indicator_const _ hEv_meas, smul_eq_mul, mul_comm]
    rw [← hind_eq, ← integral_wilsonMeasure]
    exact integral_mono hind_int hG_int hmarkov_pt
  have hprob_le : (wilsonMeasure N L β).real Ev ≤
      (Real.exp (- (β * δ))) ^ S.card * wilsonExpectation N L β G := by
    have hcinv : c⁻¹ = (Real.exp (- (β * δ))) ^ S.card := by
      dsimp only [c]
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; ring
    rw [← hcinv]
    exact (le_inv_mul_iff₀ hc_pos).mpr hint_le
  have hpow := pow_le_pow_left₀ measureReal_nonneg hprob_le (2 * M)
  refine hpow.trans ?_
  rw [mul_pow, ← pow_mul, mul_comm S.card (2 * M)]
  exact mul_le_mul_of_nonneg_left
    (wilsonExpectation_prod_exp_temporalSlabDefect_pow_le hN L heven hβ S)
    (pow_nonneg (le_of_lt (Real.exp_pos _)) _)

/-- Tensorization of the four reflected block-word bounds. The nonnegative
part of each bound is retained so that signed local observables are allowed. -/
theorem chessboard_tensor4 {α : Type*} {m : Fin 4 → ℕ}
    [∀ i, NeZero (m i)] (E : ((∀ i, ZMod (m i)) → α) → ℝ)
    (hpow : ∀ (i : Fin 4) (w : (∀ j, ZMod (m j)) → α),
      |E w| ^ (m i) ≤ ∏ t : ZMod (m i), E (fun x => w (Function.update x i t)))
    (hnonneg : ∀ (i : Fin 4) (w : (∀ j, ZMod (m j)) → α) (t : ZMod (m i)),
      0 ≤ E (fun x => w (Function.update x i t)))
    (w : (∀ j, ZMod (m j)) → α) :
    |E w| ^ Fintype.card (∀ i, ZMod (m i)) ≤
      ∏ t : (∀ i, ZMod (m i)), E (fun _ => w t) := by
  classical
  let w₁ (t₀ : ZMod (m 0)) (x : ∀ i, ZMod (m i)) : α := w (Function.update x 0 t₀)
  let w₂ (t₀ : ZMod (m 0)) (t₁ : ZMod (m 1)) (x : ∀ i, ZMod (m i)) : α :=
    w₁ t₀ (Function.update x 1 t₁)
  let w₃ (t₀ : ZMod (m 0)) (t₁ : ZMod (m 1)) (t₂ : ZMod (m 2))
      (x : ∀ i, ZMod (m i)) : α := w₂ t₀ t₁ (Function.update x 2 t₂)
  let w₄ (t₀ : ZMod (m 0)) (t₁ : ZMod (m 1)) (t₂ : ZMod (m 2)) (t₃ : ZMod (m 3))
      (x : ∀ i, ZMod (m i)) : α := w₃ t₀ t₁ t₂ (Function.update x 3 t₃)
  have hProdPow {τ : Type} (s : Finset τ) {f g : τ → ℝ} (n : ℕ)
      (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, (f x) ^ n ≤ g x) :
      (∏ x ∈ s, f x) ^ n ≤ ∏ x ∈ s, g x := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun x hx => pow_nonneg (hf x hx) _) hfg
  have h1 : |E w| ^ (m 0) ≤ ∏ t₀ : ZMod (m 0), E (w₁ t₀) := hpow 0 w
  have h2 : |E w| ^ (m 0 * m 1) ≤
      ∏ t₀ : ZMod (m 0), ∏ t₁ : ZMod (m 1), E (w₂ t₀ t₁) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h1 (m 1)).trans
      (hProdPow (Finset.univ : Finset (ZMod (m 0))) (m 1) (f := fun t₀ => E (w₁ t₀))
        (g := fun t₀ => ∏ t₁ : ZMod (m 1), E (w₂ t₀ t₁)) (fun t₀ _ => hnonneg 0 w t₀) fun t₀ _ => by
        have hn : 0 ≤ E (w₁ t₀) := hnonneg 0 w t₀
        have hh := hpow 1 (w₁ t₀)
        rw [abs_of_nonneg hn] at hh
        exact hh)
  have h3 : |E w| ^ (m 0 * m 1 * m 2) ≤
      ∏ t₀ : ZMod (m 0), ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h2 (m 2)).trans ?_
    refine hProdPow (Finset.univ : Finset (ZMod (m 0))) (m 2)
      (f := fun t₀ => ∏ t₁ : ZMod (m 1), E (w₂ t₀ t₁))
      (g := fun t₀ => ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂))
      (fun t₀ _ => Finset.prod_nonneg fun t₁ _ => hnonneg 1 (w₁ t₀) t₁) fun t₀ _ => ?_
    exact hProdPow (Finset.univ : Finset (ZMod (m 1))) (m 2) (f := fun t₁ => E (w₂ t₀ t₁))
      (g := fun t₁ => ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂)) (fun t₁ _ => hnonneg 1 (w₁ t₀) t₁) fun t₁ _ => by
      have hn : 0 ≤ E (w₂ t₀ t₁) := hnonneg 1 (w₁ t₀) t₁
      have hh := hpow 2 (w₂ t₀ t₁)
      rw [abs_of_nonneg hn] at hh
      exact hh
  have h4 : |E w| ^ (m 0 * m 1 * m 2 * m 3) ≤
      ∏ t₀ : ZMod (m 0), ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), ∏ t₃ : ZMod (m 3),
        E (w₄ t₀ t₁ t₂ t₃) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h3 (m 3)).trans ?_
    refine hProdPow (Finset.univ : Finset (ZMod (m 0))) (m 3)
      (f := fun t₀ => ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂))
      (g := fun t₀ => ∏ t₁ : ZMod (m 1), ∏ t₂ : ZMod (m 2), ∏ t₃ : ZMod (m 3),
        E (w₄ t₀ t₁ t₂ t₃))
      (fun t₀ _ => Finset.prod_nonneg fun t₁ _ => Finset.prod_nonneg fun t₂ _ =>
        hnonneg 2 (w₂ t₀ t₁) t₂) fun t₀ _ => ?_
    refine hProdPow (Finset.univ : Finset (ZMod (m 1))) (m 3)
      (f := fun t₁ => ∏ t₂ : ZMod (m 2), E (w₃ t₀ t₁ t₂))
      (g := fun t₁ => ∏ t₂ : ZMod (m 2), ∏ t₃ : ZMod (m 3), E (w₄ t₀ t₁ t₂ t₃))
      (fun t₁ _ => Finset.prod_nonneg fun t₂ _ => hnonneg 2 (w₂ t₀ t₁) t₂) fun t₁ _ => ?_
    exact hProdPow (Finset.univ : Finset (ZMod (m 2))) (m 3)
      (f := fun t₂ => E (w₃ t₀ t₁ t₂))
      (g := fun t₂ => ∏ t₃ : ZMod (m 3), E (w₄ t₀ t₁ t₂ t₃)) (fun t₂ _ => hnonneg 2 (w₂ t₀ t₁) t₂) fun t₂ _ => by
      have hn : 0 ≤ E (w₃ t₀ t₁ t₂) := hnonneg 2 (w₂ t₀ t₁) t₂
      have hh := hpow 3 (w₃ t₀ t₁ t₂)
      rw [abs_of_nonneg hn] at hh
      exact hh
  let equiv4 : ((ZMod (m 0) × ZMod (m 1)) × ZMod (m 2)) × ZMod (m 3) ≃
      (∀ j : Fin 4, ZMod (m j)) :=
    { toFun := fun p => fun
        | 0 => p.1.1.1
        | 1 => p.1.1.2
        | 2 => p.1.2
        | 3 => p.2
      invFun := fun t => (((t 0, t 1), t 2), t 3)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := by intro t; funext i; fin_cases i <;> rfl }
  have hw₄ (p : ((ZMod (m 0) × ZMod (m 1)) × ZMod (m 2)) × ZMod (m 3)) :
      w₄ p.1.1.1 p.1.1.2 p.1.2 p.2 = fun _ => w (equiv4 p) := by
    funext x
    apply congrArg w
    funext i
    fin_cases i <;> simp [equiv4, Function.update]
  have hcard : Fintype.card (∀ i, ZMod (m i)) = m 0 * m 1 * m 2 * m 3 := by
    rw [Fintype.card_pi, Fin.prod_univ_four]
    simp only [ZMod.card]
  rw [hcard]
  refine h4.trans (le_of_eq ?_)
  rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
  exact Fintype.prod_equiv equiv4 _ _ fun p => congrArg E (hw₄ p)


end TruthMines.Core.MeasureTheory.GaugeTheory
