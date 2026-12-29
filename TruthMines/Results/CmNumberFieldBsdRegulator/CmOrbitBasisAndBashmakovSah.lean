module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ShortModel
public import TruthMines.Results.CmNumberFieldBsdRegulator.RealPeriodBaseAndCmAutomorphisms

/-!
# `F_CM`-Orbit Basis Extraction and Cartan-Field Bashmakov–Sah Isolation Over `GK L`

Overcomes the two arithmetic obstructions specific to multi-place CM elliptic curves (`j ∈ {0, 1728}`)
over arbitrary Galois number fields `L : IntermediateField ℚ ℂ` (`I ∈ L`, `ω₃ ∈ L`):

1. **Section 1 (`CmOrbitBasisExtraction`)**:
   Extracts an `F_CM`-independent orbit basis `B_pts : Fin R_CM → E(L)` (`0 < R_CM`) such that the
   doubled `ℤ`-tuple `(B_pts a, [ζ] (B_pts a))` is `ℤ`-linearly independent and a positive multiple
   `Q i = M_clear • P₀ i` clears all bad finite places while expressing every Galois conjugate
   `(galAutOfEmb L σ)(Q i)` as an exact `ℤ[ζ]`-linear combination
   `∑ a, (cCoeff σ i a • B_pts a + dCoeff σ i a • [ζ] (B_pts a))` with
   `cCoeff (algebraMap L ℂ) 0 0 ≠ 0`.
2. **Section 2 (`CartanFieldBashmakovSah`)**:
   Selects an unramified prime `ℓ > max 7 L_cut` with `ℓ ≡ 2 (mod 3)` (`j = 0`) or `ℓ ≡ 3 (mod 4)`
   (`j = 1728`), proves that `k_ℓ = 𝔽_ℓ[J₀] ≅ 𝔽_{ℓ²}` is the full centralizer of `J₀ = ρ₀([ζ])` in
   `Mat₂(𝔽_ℓ)` with `X^{ℓ+1} = det(X) · I₂`, deduces `Span_{𝔽_ℓ}(ρ₀(GK L)) = k_ℓ` and
   `-I₂ ∈ ρ₀(GK L)` directly from unramified local cyclotomic inertia `inertia ℓ ⊆ GK L`, and proves
   multi-level CM Bashmakov–Sah Heisenberg isolation `τ₁, τ₀, γ_heis ∈ GK L` together with the
   `ℓ`-adic symplectic norm identity
   `det[(c I₂ + d J_∞) w₁, (c I₂ + d J_∞) w₀] = (c² + t_tr c d + d²) · det[w₁, w₀]`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial MvPolynomial Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open NumberField TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Results.MultiplicativeBsdRegulator
open TruthMines.Results.UniversalBsdRegulatorAndPeriods
open TruthMines.Results.NumberFieldBsdRegulatorAndPeriods
open scoped Matrix BigOperators Polynomial Topology

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

namespace TruthMines.Results.CmNumberFieldBsdRegulator

/-! ## Section 1: `F_CM`-Orbit Basis Extraction and Exact `ℤ[ζ]`-Expansion -/

section CmOrbitBasisExtraction

/-- Doubled `ℤ`-tuple `Fin R ⊕ Fin R → G` pairing `B a` with `φ (B a)`. -/
def cmDouble {G : Type*} (φ : G → G) {R : ℕ} (B : Fin R → G) : Fin R ⊕ Fin R → G :=
  Sum.elim B (fun a ↦ φ (B a))

private lemma cmQuadNorm_pos {t : ℤ} (ht : t = -1 ∨ t = 0) {u v : ℤ} (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < u ^ 2 + t * u * v + v ^ 2 := by
  rcases ht with rfl | rfl
  · by_contra! hle
    have h4 : (2 * u - v) ^ 2 + 3 * v ^ 2 = 4 * (u ^ 2 + (-1) * u * v + v ^ 2) := by ring
    have hsq1 : 0 ≤ (2 * u - v) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ v ^ 2 := sq_nonneg _
    have hv0 : v = 0 := by
      have hv2 : v ^ 2 = 0 := by linarith
      exact eq_zero_of_pow_eq_zero hv2
    have hu0 : u = 0 := by
      have hu2 : (2 * u - v) ^ 2 = 0 := by linarith
      have h2u : 2 * u - v = 0 := eq_zero_of_pow_eq_zero hu2
      omega
    rcases huv with hu | hv
    · exact hu hu0
    · exact hv hv0
  · by_contra! hle
    have h0 : u ^ 2 + v ^ 2 ≤ 0 := by linarith
    have hu0 : u = 0 := eq_zero_of_pow_eq_zero (show u ^ 2 = 0 by nlinarith [sq_nonneg u, sq_nonneg v])
    have hv0 : v = 0 := eq_zero_of_pow_eq_zero (show v ^ 2 = 0 by nlinarith [sq_nonneg u, sq_nonneg v])
    rcases huv with hu | hv
    · exact hu hu0
    · exact hv hv0

private lemma cmQuad_conjugate_kill {G : Type*} [AddCommGroup G] (φ : G →+ G) (t : ℤ)
    (hquad : ∀ x : G, φ (φ x) - t • φ x + x = 0) (u v : ℤ) (X : G) :
    (u + t * v) • (u • X + v • φ X) - v • φ (u • X + v • φ X) =
      (u ^ 2 + t * u * v + v ^ 2) • X := by
  have hφ2 : φ (φ X) = t • φ X - X := by
    have h := hquad X
    apply eq_sub_of_add_eq
    have h' : (φ (φ X) + X) - t • φ X = φ (φ X) - t • φ X + X := by abel
    exact sub_eq_zero.mp (h'.trans h)
  rw [map_add, map_zsmul, map_zsmul, hφ2, smul_add, smul_add, smul_sub, smul_sub]
  calc (u + t * v) • (u • X) + (u + t * v) • (v • φ X) -
        (v • (u • φ X) + (v • (v • (t • φ X)) - v • (v • X)))
      = ((u + t * v) * u) • X + ((u + t * v) * v) • φ X -
          ((v * u) • φ X + ((v * (v * t)) • φ X - (v * v) • X)) := by
          simp only [smul_smul]
    _ = (((u + t * v) * u + v * v) • X) +
          (((u + t * v) * v - v * u - v * (v * t)) • φ X) := by
          rw [add_zsmul, sub_zsmul, sub_zsmul]
          abel
    _ = (u ^ 2 + t * u * v + v ^ 2) • X := by
          have hc1 : (u + t * v) * u + v * v = u ^ 2 + t * u * v + v ^ 2 := by ring
          have hc2 : (u + t * v) * v - v * u - v * (v * t) = 0 := by ring
          rw [hc1, hc2, zero_zsmul, add_zero]

private lemma cmDouble_singleton_indep {G : Type*} [AddCommGroup G] (φ : G →+ G)
    {t : ℤ} (ht : t = -1 ∨ t = 0)
    (hquad : ∀ x : G, φ (φ x) - t • φ x + x = 0)
    {P : G} (hP : ¬ IsOfFinAddOrder P) :
    LinearIndependent ℤ (cmDouble φ (![P] : Fin 1 → G)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  have hsum : g (.inl 0) • P + g (.inr 0) • φ P = 0 := by
    simpa [cmDouble, Fintype.sum_sum_type] using hg
  set u := g (.inl 0)
  set v := g (.inr 0)
  have hkill := cmQuad_conjugate_kill φ t hquad u v P
  rw [hsum, smul_zero, map_zero, smul_zero, sub_zero] at hkill
  have hnorm0 : u ^ 2 + t * u * v + v ^ 2 = 0 := by
    by_contra hne
    have hk_pos : 0 < (u ^ 2 + t * u * v + v ^ 2).natAbs := Int.natAbs_pos.mpr hne
    have hnsmul : (u ^ 2 + t * u * v + v ^ 2).natAbs • P = 0 := by
      rcases Int.natAbs_eq (u ^ 2 + t * u * v + v ^ 2) with hpos | hneg
      · have h1 : ((u ^ 2 + t * u * v + v ^ 2).natAbs : ℤ) • P = 0 := hpos ▸ hkill.symm
        simpa [natCast_zsmul] using h1
      · have h1 : -(((u ^ 2 + t * u * v + v ^ 2).natAbs : ℤ) • P) = 0 := by
          rw [← neg_smul, ← hneg]; exact hkill.symm
        simpa [natCast_zsmul] using neg_eq_zero.mp h1
    exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hk_pos, hnsmul⟩)
  have huv0 : u = 0 ∧ v = 0 := by
    by_contra hnot
    have hor : u ≠ 0 ∨ v ≠ 0 := by
      by_cases hu : u = 0
      · exact Or.inr fun hv ↦ hnot ⟨hu, hv⟩
      · exact Or.inl hu
    exact (cmQuadNorm_pos ht hor).ne' hnorm0
  rcases s with i | i <;> fin_cases i
  · exact huv0.1
  · exact huv0.2

private lemma cmBasis_step {G : Type*} [AddCommGroup G] (φ : G →+ G)
    {t : ℤ} (ht : t = -1 ∨ t = 0)
    (hquad : ∀ x : G, φ (φ x) - t • φ x + x = 0)
    {R : ℕ} (hR : 0 < R) (B : Fin R → G)
    (hB_indep : LinearIndependent ℤ (cmDouble φ B))
    (X : G) :
    ∃ (R' : ℕ) (hR' : 0 < R') (B' : Fin R' → G),
      LinearIndependent ℤ (cmDouble φ B') ∧
      B' ⟨0, hR'⟩ = B ⟨0, hR⟩ ∧
      (∀ a : Fin R, ∃ (c d : Fin R' → ℤ),
        B a = ∑ b : Fin R', (c b • B' b + d b • φ (B' b))) ∧
      (∃ (k : ℕ), 1 ≤ k ∧ ∃ (c d : Fin R' → ℤ),
        (k : ℤ) • X = ∑ b : Fin R', (c b • B' b + d b • φ (B' b))) := by
  classical
  by_cases h_ext : LinearIndependent ℤ (cmDouble φ (Fin.snoc B X))
  · refine ⟨R + 1, Nat.succ_pos R, Fin.snoc B X, h_ext, ?_, ?_, ?_⟩
    · simp [Fin.snoc, hR]; rfl
    · intro a
      refine ⟨Pi.single a.castSucc 1, 0, ?_⟩
      rw [Finset.sum_eq_single a.castSucc]
      · simp [Fin.snoc_castSucc]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · refine ⟨1, le_rfl, Pi.single (Fin.last R) 1, 0, ?_⟩
      rw [Nat.cast_one, one_zsmul, Finset.sum_eq_single (Fin.last R)]
      · simp [Fin.snoc_last]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · refine ⟨R, hR, B, hB_indep, rfl, ?_, ?_⟩
    · intro a
      refine ⟨Pi.single a 1, 0, ?_⟩
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Fintype.not_linearIndependent_iff] at h_ext
      obtain ⟨g, hg_sum, s₀, hs₀_ne⟩ := h_ext
      let u : ℤ := g (.inl (Fin.last R))
      let v : ℤ := g (.inr (Fin.last R))
      let c : Fin R → ℤ := fun a ↦ g (.inl a.castSucc)
      let d : Fin R → ℤ := fun a ↦ g (.inr a.castSucc)
      have hrel : (∑ a : Fin R, (c a • B a + d a • φ (B a))) + (u • X + v • φ X) = 0 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hg_sum
        simp only [cmDouble, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at hg_sum
        rw [Finset.sum_add_distrib]
        simpa [u, v, c, d, add_assoc, add_left_comm, add_comm] using hg_sum
      have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
        by_contra hnot
        rw [not_or, Classical.not_not, Classical.not_not] at hnot
        obtain ⟨hu0, hv0⟩ := hnot
        have hB_rel : ∑ s : Fin R ⊕ Fin R,
            (Sum.elim c d s) • cmDouble φ B s = 0 := by
          rw [Fintype.sum_sum_type]
          have h0 : u • X + v • φ X = 0 := by rw [hu0, hv0, zero_zsmul, zero_zsmul, add_zero]
          rw [h0, add_zero, Finset.sum_add_distrib] at hrel
          simpa [cmDouble] using hrel
        have hall0 := Fintype.linearIndependent_iff.mp hB_indep (Sum.elim c d) hB_rel
        apply hs₀_ne
        rcases s₀ with i | i
        · refine Fin.lastCases hu0 (fun a ↦ ?_) i
          exact hall0 (.inl a)
        · refine Fin.lastCases hv0 (fun a ↦ ?_) i
          exact hall0 (.inr a)
      have hk_pos : 0 < u ^ 2 + t * u * v + v ^ 2 := cmQuadNorm_pos ht huv_ne
      let k_nat : ℕ := (u ^ 2 + t * u * v + v ^ 2).toNat
      have hk_ge1 : 1 ≤ k_nat := by
        dsimp [k_nat]; omega
      have hk_cast : (k_nat : ℤ) = u ^ 2 + t * u * v + v ^ 2 :=
        Int.toNat_of_nonneg hk_pos.le
      have hX_eq : u • X + v • φ X = -(∑ a : Fin R, (c a • B a + d a • φ (B a))) :=
        eq_neg_of_add_eq_zero_right hrel
      have hkill := cmQuad_conjugate_kill φ t hquad u v X
      rw [hX_eq] at hkill
      let c' : Fin R → ℤ := fun a ↦ -((u + t * v) * c a + v * d a)
      let d' : Fin R → ℤ := fun a ↦ -(u * d a - v * c a)
      refine ⟨k_nat, hk_ge1, c', d', ?_⟩
      rw [hk_cast, ← hkill]
      have hφ2_B : ∀ a : Fin R, φ (φ (B a)) = t • φ (B a) - B a := by
        intro a
        have h := hquad (B a)
        apply eq_sub_of_add_eq
        have h' : (φ (φ (B a)) + B a) - t • φ (B a) = φ (φ (B a)) - t • φ (B a) + B a := by abel
        exact sub_eq_zero.mp (h'.trans h)
      rw [map_neg, smul_neg, smul_neg, sub_neg_eq_add, Finset.smul_sum, map_sum, Finset.smul_sum]
      calc -∑ x : Fin R, (u + t * v) • (c x • B x + d x • φ (B x)) +
            ∑ x : Fin R, v • φ (c x • B x + d x • φ (B x))
          = ∑ a : Fin R, (-((u + t * v) • (c a • B a + d a • φ (B a))) +
              v • φ (c a • B a + d a • φ (B a))) := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ a : Fin R, (c' a • B a + d' a • φ (B a)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [map_add, map_zsmul, map_zsmul, hφ2_B a, smul_add, smul_add, smul_sub, smul_sub]
              dsimp only [c', d']
              simp only [smul_smul]
              have hc_eq : (-((u + t * v) * c a + v * d a)) • B a =
                  -(((u + t * v) * c a) • B a) - (v * d a) • B a := by
                rw [neg_smul, add_zsmul, neg_add_rev]; abel
              have hd_eq : (-(u * d a - v * c a)) • φ (B a) =
                  -(((u + t * v) * d a) • φ (B a)) + (v * c a) • φ (B a) +
                    (v * (d a * t)) • φ (B a) := by
                have hr : -(u * d a - v * c a) =
                    -((u + t * v) * d a) + v * c a + v * (d a * t) := by ring
                rw [hr, add_zsmul, add_zsmul, neg_smul]
              rw [hc_eq, hd_eq]
              abel

private lemma cmLinearComb_trans {G : Type*} [AddCommGroup G] (φ : G →+ G) (t : ℤ)
    (hquad : ∀ x : G, φ (φ x) - t • φ x + x = 0)
    {R R' : ℕ} (B : Fin R → G) (B' : Fin R' → G)
    (hB : ∀ a : Fin R, ∃ (u v : Fin R' → ℤ),
      B a = ∑ b : Fin R', (u b • B' b + v b • φ (B' b)))
    (c d : Fin R → ℤ) :
    ∃ (c' d' : Fin R' → ℤ),
      (∑ a : Fin R, (c a • B a + d a • φ (B a))) =
        ∑ b : Fin R', (c' b • B' b + d' b • φ (B' b)) := by
  choose u v huv using hB
  have hφ2 : ∀ b : Fin R', φ (φ (B' b)) = t • φ (B' b) - B' b := by
    intro b
    have h := hquad (B' b)
    apply eq_sub_of_add_eq
    have h' : (φ (φ (B' b)) + B' b) - t • φ (B' b) = φ (φ (B' b)) - t • φ (B' b) + B' b := by
      abel
    exact sub_eq_zero.mp (h'.trans h)
  refine ⟨fun b ↦ ∑ a : Fin R, (c a * u a b - d a * v a b),
    fun b ↦ ∑ a : Fin R, (c a * v a b + d a * (u a b + t * v a b)), ?_⟩
  have hterm : ∀ a : Fin R,
      c a • B a + d a • φ (B a) =
        ∑ b : Fin R',
          ((c a * u a b - d a * v a b) • B' b +
            (c a * v a b + d a * (u a b + t * v a b)) • φ (B' b)) := by
    intro a
    rw [huv a, Finset.smul_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_add, map_zsmul, map_zsmul, hφ2 b, smul_add, smul_add, smul_sub, smul_sub]
    simp only [smul_smul]
    rw [sub_zsmul, add_zsmul, mul_add, add_zsmul]
    have hmul_t : d a * (t * v a b) = d a * (v a b * t) := by ring
    rw [hmul_t]
    abel
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]

private lemma cmBasis_extend_fin {G : Type*} [AddCommGroup G] (φ : G →+ G)
    {t : ℤ} (ht : t = -1 ∨ t = 0)
    (hquad : ∀ x : G, φ (φ x) - t • φ x + x = 0)
    {P_base : G} (hP_base : ¬ IsOfFinAddOrder P_base)
    {m : ℕ} (S : Fin m → G) :
    ∃ (R : ℕ) (hR : 0 < R) (B : Fin R → G),
      LinearIndependent ℤ (cmDouble φ B) ∧
      B ⟨0, hR⟩ = P_base ∧
      ∀ j : Fin m, ∃ (k : ℕ), 1 ≤ k ∧ ∃ (c d : Fin R → ℤ),
        (k : ℤ) • S j = ∑ a : Fin R, (c a • B a + d a • φ (B a)) := by
  induction m with
  | zero =>
    exact ⟨1, Nat.one_pos, ![P_base], cmDouble_singleton_indep φ ht hquad hP_base, rfl,
      fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨R, hR, B, hB_indep, hB0, hex_prev⟩ := ih (S ∘ Fin.castSucc)
    obtain ⟨R', hR', B', hB'_indep, hB'0, hB_to_B', hk_last, hkl_ge1, cl, dl, hlast_eq⟩ :=
      cmBasis_step φ ht hquad hR B hB_indep (S (Fin.last m))
    refine ⟨R', hR', B', hB'_indep, hB'0.trans hB0, fun j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · exact ⟨hk_last, hkl_ge1, cl, dl, hlast_eq⟩
    · obtain ⟨k₀, hk₀_ge1, c₀, d₀, hj₀_eq⟩ := hex_prev j₀
      obtain ⟨c', d', htr⟩ := cmLinearComb_trans φ t hquad B B' hB_to_B' c₀ d₀
      exact ⟨k₀, hk₀_ge1, c', d', hj₀_eq.trans htr⟩

/-- Extracts a bad-place-cleared multiple `Q i = M_clear • P₀ i` together with an `F_CM`-independent
orbit basis `B_pts : Fin R_CM → E(L)` (`0 < R_CM`) whose doubled `ℤ`-tuple `(B_pts a, [ζ] (B_pts a))`
is `ℤ`-linearly independent, expressing every Galois conjugate `(galAutOfEmb L σ)(Q i)` as an exact
`ℤ[ζ]`-combination `∑ a, (cCoeff σ i a • B_pts a + dCoeff σ i a • [ζ] (B_pts a))` with
`cCoeff (algebraMap L ℂ) 0 0 ≠ 0` and `dCoeff (algebraMap L ℂ) 0 0 = 0`. -/
theorem exists_cm_galois_orbit_free_basis_and_bad_clearing
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (hI_L : I ∈ L) {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0)
    (isJ0 : Bool) {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hAB : cmShortCond isJ0 A B)
    {r : ℕ} (hr : 0 < r)
    {P₀ : Fin r → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hP₀ : LinearIndependent ℤ P₀) :
    let E_L := shortWeierstrassCurve (A : L) (B : L)
    let φ_L := cmEndoEquiv isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃)
    ∃ (M_clear : ℕ), 1 ≤ M_clear ∧
      let Q : Fin r → E_L.toAffine.Point := fun i ↦ M_clear • P₀ i
      LinearIndependent ℤ Q ∧
      (∀ (σ : L →+* ℂ) (i : Fin r) (v : FinitePlace L),
        v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
        mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q i) ∈
          finitePlaceFormalDiskSubgroup A B v) ∧
      ∃ (R_CM : ℕ) (hR_pos : 0 < R_CM)
        (B_pts : Fin R_CM → E_L.toAffine.Point)
        (cCoeff dCoeff : (L →+* ℂ) → Fin r → Fin R_CM → ℤ),
        LinearIndependent ℤ (cmDouble φ_L B_pts) ∧
        cCoeff (algebraMap L ℂ) ⟨0, hr⟩ ⟨0, hR_pos⟩ ≠ 0 ∧
        dCoeff (algebraMap L ℂ) ⟨0, hr⟩ ⟨0, hR_pos⟩ = 0 ∧
        (∀ (σ : L →+* ℂ) (i : Fin r),
          mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q i) =
            ∑ a : Fin R_CM, (cCoeff σ i a • B_pts a + dCoeff σ i a • φ_L (B_pts a))) := by
  classical
  dsimp only
  let E_₀ := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_L := shortWeierstrassCurve (A : L) (B : L)
  have hEL_eq : E_₀.baseChange L = E_L := by ext <;> simp [E_₀, E_L, shortWeierstrassCurve]
  let _ : E_L.IsElliptic := hEL_eq ▸ inferInstanceAs (E_₀.baseChange L).IsElliptic
  let φ_L := cmEndoEquiv isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃)
  have ht_cases : cmTrace isJ0 = -1 ∨ cmTrace isJ0 = 0 := by
    cases isJ0 <;> simp [cmTrace]
  have hquad_L : ∀ x : E_L.toAffine.Point,
      φ_L.toAddMonoidHom (φ_L.toAddMonoidHom x) - cmTrace isJ0 • φ_L.toAddMonoidHom x + x = 0 :=
    cmEndoEquiv_quad isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃)
  obtain ⟨M₁, hM₁_ge1, hQ₁_indep, hQ₁_bad, _⟩ :=
    exists_galois_orbit_free_basis_and_bad_clearing L hr hP₀
  let Q₁ : Fin r → E_L.toAffine.Point := fun i ↦ M₁ • P₀ i
  have hQ₁0_inf : ¬ IsOfFinAddOrder (Q₁ ⟨0, hr⟩) := by
    intro hfin
    obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    let g : Fin r → ℤ := Pi.single ⟨0, hr⟩ (k : ℤ)
    have hsum : ∑ i : Fin r, g i • Q₁ i = 0 := by
      rw [Finset.sum_eq_single ⟨0, hr⟩
        (fun j _ hj ↦ by simp [g, Pi.single_eq_of_ne hj])
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simpa [g, natCast_zsmul] using hk0
    have h0 := Fintype.linearIndependent_iff.mp hQ₁_indep g hsum ⟨0, hr⟩
    simp [g] at h0; omega
  let e_idx : ((L →+* ℂ) × Fin r) ≃ Fin (Fintype.card ((L →+* ℂ) × Fin r)) :=
    Fintype.equivFin ((L →+* ℂ) × Fin r)
  let orbPt (p : (L →+* ℂ) × Fin r) : E_L.toAffine.Point :=
    mapShortPointRingHom A B (galAutOfEmb L p.1).toRingHom (Q₁ p.2)
  obtain ⟨R_CM, hR_pos, B_pts, hB_indep, hB0, hex_orb⟩ :=
    cmBasis_extend_fin φ_L.toAddMonoidHom ht_cases hquad_L hQ₁0_inf (orbPt ∘ e_idx.symm)
  choose k_fn hk_ge1 c_raw d_raw horb_eq using fun p : (L →+* ℂ) × Fin r ↦ hex_orb (e_idx p)
  have horb_eq' : ∀ p : (L →+* ℂ) × Fin r,
      (k_fn p : ℤ) • orbPt p =
        ∑ a : Fin R_CM, (c_raw p a • B_pts a + d_raw p a • φ_L (B_pts a)) := by
    intro p
    have hp := horb_eq p
    change (k_fn p : ℤ) • orbPt (e_idx.symm (e_idx p)) =
      ∑ a : Fin R_CM, (c_raw p a • B_pts a + d_raw p a • φ_L (B_pts a)) at hp
    simpa only [Equiv.symm_apply_apply] using hp
  let M₂ : ℕ := ∏ p : (L →+* ℂ) × Fin r, k_fn p
  have hM₂_ge1 : 1 ≤ M₂ := Finset.one_le_prod fun p _ ↦ hk_ge1 p
  let M_clear : ℕ := M₂ * M₁
  have hM_ge1 : 1 ≤ M_clear := Nat.mul_le_mul hM₂_ge1 hM₁_ge1
  let Q : Fin r → E_L.toAffine.Point := fun i ↦ M_clear • P₀ i
  have hQ_eq_M₂ : ∀ i : Fin r, Q i = M₂ • Q₁ i := fun i ↦ mul_nsmul' (P₀ i) M₂ M₁
  have hM_int_ne0 : (M_clear : ℤ) ≠ 0 := by omega
  have hQ_indep : LinearIndependent ℤ Q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ j : Fin r, (c j * (M_clear : ℤ)) • P₀ j = 0 := by
      have heq : (∑ j : Fin r, (c j * (M_clear : ℤ)) • P₀ j) = ∑ j : Fin r, c j • Q j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [Q]; rw [← natCast_zsmul, smul_smul]
      exact heq.trans hc
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hP₀ _ hsum i)).resolve_right hM_int_ne0
  have hQ_bad : ∀ (σ : L →+* ℂ) (i : Fin r) (v : FinitePlace L),
      v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
      mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q i) ∈
        finitePlaceFormalDiskSubgroup A B v := by
    intro σ i v hv
    rw [hQ_eq_M₂ i, map_nsmul]
    exact (finitePlaceFormalDiskSubgroup A B v).nsmul_mem (hQ₁_bad σ i v hv) M₂
  let q_quot (p : (L →+* ℂ) × Fin r) : ℕ := M₂ / k_fn p
  have hq_mul : ∀ p : (L →+* ℂ) × Fin r, q_quot p * k_fn p = M₂ := fun p ↦
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem k_fn (Finset.mem_univ p))
  let σ₀ : L →+* ℂ := algebraMap L ℂ
  let cCoeff (σ : L →+* ℂ) (i : Fin r) (a : Fin R_CM) : ℤ :=
    if σ = σ₀ ∧ i = ⟨0, hr⟩ then
      if a = ⟨0, hR_pos⟩ then (M₂ : ℤ) else 0
    else
      (q_quot (σ, i) : ℤ) * c_raw (σ, i) a
  let dCoeff (σ : L →+* ℂ) (i : Fin r) (a : Fin R_CM) : ℤ :=
    if σ = σ₀ ∧ i = ⟨0, hr⟩ then 0
    else (q_quot (σ, i) : ℤ) * d_raw (σ, i) a
  refine ⟨M_clear, hM_ge1, hQ_indep, hQ_bad, R_CM, hR_pos, B_pts, cCoeff, dCoeff, hB_indep,
    ?_, ?_, ?_⟩
  · dsimp [cCoeff, σ₀]; simp; omega
  · dsimp [dCoeff, σ₀]; simp
  · intro σ i
    change mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q i) = _
    rw [hQ_eq_M₂ i, map_nsmul]
    by_cases h0 : σ = σ₀ ∧ i = ⟨0, hr⟩
    · rcases h0 with ⟨rfl, rfl⟩
      have hid_aut : (galAutOfEmb L σ₀).toRingHom = RingHom.id L := by
        dsimp [σ₀]
        rw [galAutOfEmb_algebraMap]
        rfl
      have hid_pt : mapShortPointRingHom A B (galAutOfEmb L σ₀).toRingHom (Q₁ ⟨0, hr⟩) =
          Q₁ ⟨0, hr⟩ := by
        rw [hid_aut]
        cases hq : Q₁ ⟨0, hr⟩ with
        | zero => exact map_zero _
        | some x y hns => rfl
      rw [hid_pt, ← hB0]
      rw [Finset.sum_eq_single ⟨0, hR_pos⟩]
      · dsimp [cCoeff, dCoeff]; simp [natCast_zsmul]
      · intro a _ ha
        dsimp [cCoeff, dCoeff]; simp [ha]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · have h1 : (M₂ : ℕ) • orbPt (σ, i) = (q_quot (σ, i) : ℤ) • ((k_fn (σ, i) : ℤ) • orbPt (σ, i)) := by
        rw [← hq_mul (σ, i), mul_nsmul', ← natCast_zsmul, ← natCast_zsmul]
      change (M₂ : ℕ) • orbPt (σ, i) = _
      rw [h1, horb_eq' (σ, i), Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [cCoeff, dCoeff]
      simp only [h0, ↓reduceIte]
      rw [smul_add, smul_smul, smul_smul]

end CmOrbitBasisExtraction

/-! ## Section 2: Unramified Supersingular Congruence Primes, Cartan Field `𝔽_ℓ[J₀]`, and CM Bashmakov–Sah -/

section CartanFieldBashmakovSah

local instance instNeZeroEllLvlCM (ℓ : ℕ) [NeZero ℓ] (n : ℕ) : NeZero (ellLvl ℓ n) :=
  ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩

private lemma exists_prime_factor_mod4_eq3 : ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm_ne1 : m ≠ 1 := by omega
    have hp : m.minFac.Prime := Nat.minFac_prime hm_ne1
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hp_not2 : m.minFac ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      omega
    have hp_odd : m.minFac % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_not2
    have hp_mod4 : m.minFac % 4 = 1 ∨ m.minFac % 4 = 3 := by omega
    rcases hp_mod4 with h1 | h3
    · let q := m / m.minFac
      have hmq : m.minFac * q = m := Nat.mul_div_cancel' hdvd
      have hq_mod : q % 4 = 3 := by
        have hmul_mod : (m.minFac * q) % 4 = ((m.minFac % 4) * (q % 4)) % 4 := Nat.mul_mod _ _ 4
        rw [hmq, hm, h1, one_mul, Nat.mod_mod] at hmul_mod
        exact hmul_mod.symm
      have hq_lt : q < m := Nat.div_lt_self (by omega) hp.one_lt
      obtain ⟨p', hp'p, hp'dvd, hp'3⟩ := ih q hq_lt hq_mod
      exact ⟨p', hp'p, dvd_trans hp'dvd ⟨m.minFac, by rw [mul_comm, hmq]⟩, hp'3⟩
    · exact ⟨m.minFac, hp, hdvd, h3⟩

private lemma exists_prime_factor_mod3_eq2 : ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm_ne1 : m ≠ 1 := by omega
    have hp : m.minFac.Prime := Nat.minFac_prime hm_ne1
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hp_not3 : m.minFac ≠ 3 := by
      intro h3
      rw [h3] at hdvd
      omega
    have hp_gt0 : m.minFac % 3 ≠ 0 := by
      intro h0
      have h3_dvd : 3 ∣ m.minFac := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hp).mp h3_dvd with h1 | h3
      · omega
      · exact hp_not3 h3.symm
    have hp_mod3 : m.minFac % 3 = 1 ∨ m.minFac % 3 = 2 := by omega
    rcases hp_mod3 with h1 | h2
    · let q := m / m.minFac
      have hmq : m.minFac * q = m := Nat.mul_div_cancel' hdvd
      have hq_mod : q % 3 = 2 := by
        have hmul_mod : (m.minFac * q) % 3 = ((m.minFac % 3) * (q % 3)) % 3 := Nat.mul_mod _ _ 3
        rw [hmq, hm, h1, one_mul, Nat.mod_mod] at hmul_mod
        exact hmul_mod.symm
      have hq_lt : q < m := Nat.div_lt_self (by omega) hp.one_lt
      obtain ⟨p', hp'p, hp'dvd, hp'2⟩ := ih q hq_lt hq_mod
      exact ⟨p', hp'p, dvd_trans hp'dvd ⟨m.minFac, by rw [mul_comm, hmq]⟩, hp'2⟩
    · exact ⟨m.minFac, hp, hdvd, h2⟩

/-- Infinitely many primes `ℓ > N` satisfy `ℓ ≡ 2 (mod 3)` (`isJ0 = true`) or `ℓ ≡ 3 (mod 4)`
(`isJ0 = false`). -/
theorem exists_prime_gt_cm_congr (isJ0 : Bool) (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ℓ.Prime ∧ (if isJ0 then ℓ % 3 = 2 else ℓ % 4 = 3) := by
  have hfac_pos : 0 < Nat.factorial (N + 1) := Nat.factorial_pos (N + 1)
  cases isJ0
  · let M := 4 * Nat.factorial (N + 1) - 1
    have hM_mod : M % 4 = 3 := by dsimp [M]; omega
    obtain ⟨ℓ, hℓp, hℓ_dvd, hℓ_mod⟩ := exists_prime_factor_mod4_eq3 M hM_mod
    refine ⟨ℓ, ?_, hℓp, hℓ_mod⟩
    by_contra! hle
    have hdvd_fac : ℓ ∣ 4 * Nat.factorial (N + 1) :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hℓp.pos (by omega)) 4
    have hadd : M + 1 = 4 * Nat.factorial (N + 1) := by dsimp [M]; omega
    have hdvd1 : ℓ ∣ 1 := (Nat.dvd_add_right hℓ_dvd).mp (hadd ▸ hdvd_fac)
    exact hℓp.not_dvd_one hdvd1
  · let M := 3 * Nat.factorial (N + 1) - 1
    have hM_mod : M % 3 = 2 := by dsimp [M]; omega
    obtain ⟨ℓ, hℓp, hℓ_dvd, hℓ_mod⟩ := exists_prime_factor_mod3_eq2 M hM_mod
    refine ⟨ℓ, ?_, hℓp, hℓ_mod⟩
    by_contra! hle
    have hdvd_fac : ℓ ∣ 3 * Nat.factorial (N + 1) :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hℓp.pos (by omega)) 3
    have hadd : M + 1 = 3 * Nat.factorial (N + 1) := by dsimp [M]; omega
    have hdvd1 : ℓ ∣ 1 := (Nat.dvd_add_right hℓ_dvd).mp (hadd ▸ hdvd_fac)
    exact hℓp.not_dvd_one hdvd1

private lemma no_cm_quad_root_zmod (isJ0 : Bool) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ7 : 7 ≤ ℓ)
    (hcongr : if isJ0 then ℓ % 3 = 2 else ℓ % 4 = 3) (x : ZMod ℓ) :
    x ^ 2 - (cmTrace isJ0 : ZMod ℓ) * x + 1 ≠ 0 := by
  have hℓp : ℓ.Prime := Fact.out
  intro hroot
  have hx_ne0 : x ≠ 0 := by
    rintro rfl; simp at hroot
  have hflt : x ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne0
  cases isJ0
  · dsimp [cmTrace] at hroot
    have hx2 : x ^ 2 = -1 := by linear_combination hroot
    have hmod : ℓ % 4 = 3 := hcongr
    let q := ℓ / 4
    have hℓ_eq : ℓ - 1 = 2 * (2 * q + 1) := by dsimp [q]; omega
    rw [hℓ_eq, pow_mul, hx2, Odd.neg_one_pow ⟨q, rfl⟩] at hflt
    have h2 : ((2 : ℕ) : ZMod ℓ) = 0 := by linear_combination -hflt
    have hdvd2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2
    have : ℓ ≤ 2 := Nat.le_of_dvd two_pos hdvd2
    omega
  · dsimp [cmTrace] at hroot
    have hx3 : x ^ 3 = 1 := by linear_combination (x - 1) * hroot
    have hx_ne1 : x ≠ 1 := by
      rintro rfl
      have h3 : ((3 : ℕ) : ZMod ℓ) = 0 := by linear_combination hroot
      have hdvd3 : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h3
      have : ℓ ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
      omega
    have hmod : ℓ % 3 = 2 := hcongr
    let q := ℓ / 3
    have hℓ_eq : ℓ - 1 = 3 * q + 1 := by dsimp [q]; omega
    rw [hℓ_eq, pow_add, pow_mul, hx3, one_pow, one_mul, pow_one] at hflt
    exact hx_ne1 hflt


/-- `2 × 2` Cayley–Hamilton identity `M * M = M.trace • M - M.det • 1` over any commutative ring. -/
theorem mat2_cayley_hamilton {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = M.trace • M - M.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Symplectic `2 × 2` determinant scaling `[M w₁, M w₀] = M.det * [w₁, w₀]`. -/
theorem mat2_symp_det_mulVec {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (w₁ w₀ : Fin 2 → R) :
    (M.mulVec w₁ 0) * (M.mulVec w₀ 1) - (M.mulVec w₁ 1) * (M.mulVec w₀ 0) =
      M.det * (w₁ 0 * w₀ 1 - w₁ 1 * w₀ 0) := by
  simp only [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Determinant `(c • 1 + d • J).det = c² + t c d + d²` whenever `J.trace = t` and `J.det = 1`. -/
theorem cmMat_det_of_trace_det {R : Type*} [CommRing R] (t : ℤ)
    {J : Matrix (Fin 2) (Fin 2) R} (htr : J.trace = (t : R)) (hdet : J.det = 1) (c d : R) :
    (c • (1 : Matrix (Fin 2) (Fin 2) R) + d • J).det = c ^ 2 + (t : R) * c * d + d ^ 2 := by
  have htr' : J 0 0 + J 1 1 = (t : R) := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hdet' : J 0 0 * J 1 1 - J 0 1 * J 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have h01 : ((1 : Matrix (Fin 2) (Fin 2) R) 0 1) = 0 := Matrix.one_apply_ne (by decide)
  have h10 : ((1 : Matrix (Fin 2) (Fin 2) R) 1 0) = 0 := Matrix.one_apply_ne (by decide)
  have h00 : ((1 : Matrix (Fin 2) (Fin 2) R) 0 0) = 1 := Matrix.one_apply_eq 0
  have h11 : ((1 : Matrix (Fin 2) (Fin 2) R) 1 1) = 1 := Matrix.one_apply_eq 1
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    h00, h11, h01, h10, mul_one, mul_zero, zero_add]
  linear_combination c * d * htr' + d ^ 2 * hdet'

/-- If `J * J = t • J - 1` and `J 1 0` is invertible in `R`, then `J.trace = t` and `J.det = 1`. -/
theorem cmMat_trace_and_det_of_unit10 {R : Type*} [CommRing R] (t : ℤ)
    {J : Matrix (Fin 2) (Fin 2) R} (hJ : J * J = (t : R) • J - 1)
    (u : Rˣ) (hu : (u : R) = J 1 0) :
    J.trace = (t : R) ∧ J.det = 1 := by
  have hch : J.trace • J - J.det • 1 = (t : R) • J - 1 :=
    (mat2_cayley_hamilton J).symm.trans hJ
  have h10 := congrFun (congrFun hch 1) 0
  have hone10 : ((1 : Matrix (Fin 2) (Fin 2) R) 1 0) = 0 := Matrix.one_apply_ne (by decide)
  simp only [Matrix.sub_apply, Matrix.smul_apply, hone10,
    smul_eq_mul, mul_zero, sub_zero, ← hu] at h10
  have htr : J.trace = (t : R) := by
    calc J.trace = (J.trace * (u : R)) * (↑u⁻¹ : R) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ((t : R) * (u : R)) * (↑u⁻¹ : R) := by rw [h10]
      _ = (t : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
  have h00 := congrFun (congrFun hch 0) 0
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, htr] at h00
  exact ⟨htr, by linear_combination -h00⟩

/-- Centralizer decomposition: if `J 1 0` is a unit `(u : R)` and `M * J = J * M`, then
`M = c • 1 + d • J` explicitly with `d = M 1 0 * u⁻¹` and `c = M 0 0 - d * J 0 0`. -/
theorem cmMat_comm_of_unit10 {R : Type*} [CommRing R]
    {J M : Matrix (Fin 2) (Fin 2) R} (u : Rˣ) (hu : (u : R) = J 1 0)
    (hcomm : M * J = J * M) :
    let d : R := M 1 0 * (↑u⁻¹ : R)
    let c : R := M 0 0 - d * J 0 0
    M = c • 1 + d • J := by
  intro d c
  let N : Matrix (Fin 2) (Fin 2) R := M - (c • 1 + d • J)
  have hN00 : N 0 0 = 0 := by
    dsimp [N, c]; simp [Matrix.one_apply_eq]
  have hN10 : N 1 0 = 0 := by
    have hone10 : ((1 : Matrix (Fin 2) (Fin 2) R) 1 0) = 0 := Matrix.one_apply_ne (by decide)
    change M 1 0 - (c * (1 : Matrix (Fin 2) (Fin 2) R) 1 0 + d * J 1 0) = 0
    dsimp [d]
    rw [hone10, mul_zero, zero_add, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_self]
  have hN_comm : N * J = J * N := by
    dsimp [N]
    rw [Matrix.sub_mul, Matrix.mul_sub, hcomm, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
  have hN01 : N 0 1 = 0 := by
    have h := congrFun (congrFun hN_comm 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hN00, hN10, zero_mul, mul_zero,
      zero_add, add_zero, ← hu] at h
    calc N 0 1 = (N 0 1 * (u : R)) * (↑u⁻¹ : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [h, zero_mul]
  have hN11 : N 1 1 = 0 := by
    have h := congrFun (congrFun hN_comm 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hN00, hN10, zero_mul, mul_zero,
      zero_add, add_zero, ← hu] at h
    calc N 1 1 = (N 1 1 * (u : R)) * (↑u⁻¹ : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [h, zero_mul]
  have hN0 : N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hN00
    · exact hN01
    · exact hN10
    · exact hN11
  exact sub_eq_zero.mp hN0

private lemma cmMat_zmod_entry10_ne_zero (isJ0 : Bool) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ7 : 7 ≤ ℓ)
    (hcongr : if isJ0 then ℓ % 3 = 2 else ℓ % 4 = 3)
    {J₀ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)}
    (hJ₀ : J₀ * J₀ = (cmTrace isJ0 : ZMod ℓ) • J₀ - 1) :
    J₀ 1 0 ≠ 0 := by
  intro h10
  have h00 := congrFun (congrFun hJ₀ 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
  refine no_cm_quad_root_zmod isJ0 hℓ7 hcongr (J₀ 0 0) ?_
  linear_combination h00

private lemma cmMat_pow_ell_add_one_zmod (isJ0 : Bool) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ7 : 7 ≤ ℓ)
    (hcongr : if isJ0 then ℓ % 3 = 2 else ℓ % 4 = 3)
    {J₀ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)}
    (hJ₀ : J₀ * J₀ = (cmTrace isJ0 : ZMod ℓ) • J₀ - 1) (c d : ZMod ℓ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) + d • J₀) ^ (ℓ + 1) =
      (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) + d • J₀).det • 1 := by
  have hℓp : ℓ.Prime := Fact.out
  have h10_ne : J₀ 1 0 ≠ 0 := cmMat_zmod_entry10_ne_zero isJ0 hℓ7 hcongr hJ₀
  obtain ⟨htr, hdet⟩ := cmMat_trace_and_det_of_unit10 (cmTrace isJ0) hJ₀ (Units.mk0 _ h10_ne) rfl
  have hJ_sq : J₀ ^ 2 = (cmTrace isJ0 : ZMod ℓ) • J₀ - 1 := by rw [sq, hJ₀]
  have hJ_pow_ell : J₀ ^ ℓ = (cmTrace isJ0 : ZMod ℓ) • 1 - J₀ := by
    cases isJ0
    · dsimp [cmTrace] at hJ_sq ⊢
      have hsq_neg : J₀ ^ 2 = -1 := by simpa using hJ_sq
      have hmod : ℓ % 4 = 3 := hcongr
      let q := ℓ / 4
      have hℓ_eq : ℓ = 2 * (2 * q + 1) + 1 := by dsimp [q]; omega
      calc J₀ ^ ℓ = J₀ ^ (2 * (2 * q + 1) + 1) := by rw [← hℓ_eq]
        _ = ((0 : ℤ) : ZMod ℓ) • 1 - J₀ := by
            rw [pow_add, pow_mul, hsq_neg, Odd.neg_one_pow ⟨q, rfl⟩, pow_one]
            simp
    · dsimp [cmTrace] at hJ_sq ⊢
      have hsq_j0 : J₀ ^ 2 = -J₀ - 1 := by
        ext i j; have h := congrFun (congrFun hJ_sq i) j; simpa using h
      have hJ3 : J₀ ^ 3 = 1 := by
        calc J₀ ^ 3 = J₀ ^ 2 * J₀ := by rw [pow_succ, sq]
          _ = (-J₀ - 1) * J₀ := by rw [hsq_j0]
          _ = -(J₀ ^ 2) - J₀ := by rw [sub_mul, neg_mul, one_mul, sq]
          _ = -(-J₀ - 1) - J₀ := by rw [hsq_j0]
          _ = 1 := by abel
      have hmod : ℓ % 3 = 2 := hcongr
      let q := ℓ / 3
      have hℓ_eq : ℓ = 3 * q + 2 := by dsimp [q]; omega
      calc J₀ ^ ℓ = J₀ ^ (3 * q + 2) := by rw [← hℓ_eq]
        _ = ((-1 : ℤ) : ZMod ℓ) • 1 - J₀ := by
            rw [pow_add, pow_mul, hJ3, one_pow, one_mul, hsq_j0]
            ext i j; simp; ring
  have hcomm_cd : Commute (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ))) (d • J₀) := by
    change (c • 1) * (d • J₀) = (d • J₀) * (c • 1)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_comm]
  have hpow_ell : (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) + d • J₀) ^ ℓ =
      (c + (cmTrace isJ0 : ZMod ℓ) * d) • 1 - d • J₀ := by
    rw [hcomm_cd.add_pow]
    have hsplit : Finset.range (ℓ + 1) = insert 0 (insert ℓ (Finset.Ioo 0 ℓ)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    have h0_not : (0 : ℕ) ∉ insert ℓ (Finset.Ioo 0 ℓ) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have hℓ_not : ℓ ∉ Finset.Ioo 0 ℓ := by simp
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hℓ_not]
    have hmid : ∑ k ∈ Finset.Ioo 0 ℓ,
        (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ))) ^ k * (d • J₀) ^ (ℓ - k) *
          (Nat.choose ℓ k : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ioo] at hk
      have hch0 : ((Nat.choose ℓ k : ℕ) : ZMod ℓ) = 0 :=
        (ZMod.natCast_eq_zero_iff _ ℓ).mpr (hℓp.dvd_choose_self (by omega) hk.2)
      have hmat0 : (Nat.choose ℓ k : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 0 := by
        ext i j; simp [Matrix.natCast_apply, hch0]
      rw [hmat0, mul_zero]
    rw [hmid, add_zero, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
      _root_.smul_pow, _root_.smul_pow, one_pow, ZMod.pow_card, ZMod.pow_card, hJ_pow_ell]
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rw [pow_succ, hpow_ell, cmMat_det_of_trace_det (cmTrace isJ0) htr hdet c d]
  have hmul :
      ((c + (cmTrace isJ0 : ZMod ℓ) * d) • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) - d • J₀) *
        (c • 1 + d • J₀) =
      (c * (c + (cmTrace isJ0 : ZMod ℓ) * d)) • 1 +
        ((cmTrace isJ0 : ZMod ℓ) * d ^ 2) • J₀ - (d ^ 2) • (J₀ * J₀) := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hmul, hJ₀]
  ext i j; by_cases hij : i = j <;> simp [hij] <;> ring

private lemma exists_nonsquare_unit_zmod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ7 : 7 ≤ ℓ) :
    ∃ u : (ZMod ℓ)ˣ, ∀ c : ZMod ℓ, c ^ 2 ≠ u.val := by
  let sqFn : ZMod ℓ → ZMod ℓ := fun c ↦ c ^ 2
  have hnot_inj : ¬ Function.Injective sqFn := by
    intro hinj
    have heq : sqFn 1 = sqFn (-1) := by dsimp [sqFn]; ring
    have h1 : (1 : ZMod ℓ) = -1 := hinj heq
    have h2 : ((2 : ℕ) : ZMod ℓ) = 0 := by linear_combination h1
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2
    have : ℓ ≤ 2 := Nat.le_of_dvd two_pos hdvd
    omega
  have hnot_surj : ¬ Function.Surjective sqFn := fun hsurj ↦
    hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective, not_forall] at hnot_surj
  obtain ⟨y, hy⟩ := hnot_surj
  rw [not_exists] at hy
  have hy_ne0 : y ≠ 0 := by
    rintro rfl
    exact hy 0 (by dsimp [sqFn]; ring)
  exact ⟨Units.mk0 y hy_ne0, fun c hc ↦ hy c hc⟩


private lemma affineCurveEqPointEquiv_some_apply {F : Type*} [Field F] [DecidableEq F]
    {C₁ C₂ : WeierstrassCurve.Affine F} (h : C₁ = C₂) (x y : F)
    (hns₁ : C₁.Nonsingular x y) (hns₂ : C₂.Nonsingular x y) :
    affineCurveEqPointEquiv h (Point.some x y hns₁) = Point.some x y hns₂ := by
  subst h; rfl

private lemma affineCurveEqPointEquiv_symm_some_apply {F : Type*} [Field F] [DecidableEq F]
    {C₁ C₂ : WeierstrassCurve.Affine F} (h : C₁ = C₂) (x y : F)
    (hns₂ : C₂.Nonsingular x y) (hns₁ : C₁.Nonsingular x y) :
    (affineCurveEqPointEquiv h).symm (Point.some x y hns₂) = Point.some x y hns₁ := by
  subst h; rfl

theorem cmQbarZeta_quad (isJ0 : Bool) {L : IntermediateField ℚ ℂ} [NumberField L]
    (hI_L : I ∈ L) {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0) :
    (inclQbar L (cmZeta isJ0 hI_L ω₃)) ^ 2 -
      (cmTrace isJ0 : qbar) * inclQbar L (cmZeta isJ0 hI_L ω₃) + 1 = 0 := by
  have hL := congrArg (inclQbar L) (cmZeta_quad isJ0 hI_L hω₃)
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_intCast, map_zero] using hL

/-- `qbar`-level CM additive automorphism `[ζ]` on
`Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar`. -/
def cmQbarEndo (isJ0 : Bool) {L : IntermediateField ℚ ℂ} [NumberField L]
    (hI_L : I ∈ L) {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0)
    {A B : ℤ} (hAB : cmShortCond isJ0 A B) :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point ≃+
      (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
  let h_eq : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  (affineCurveEqPointEquiv h_eq).trans
    ((cmEndoEquiv isJ0 hAB (cmQbarZeta_quad isJ0 hI_L hω₃)).trans
      (affineCurveEqPointEquiv h_eq).symm)

theorem toQbarPointNF_cmEndoEquiv (isJ0 : Bool) {L : IntermediateField ℚ ℂ} [NumberField L]
    (hI_L : I ∈ L) {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0)
    {A B : ℤ} (hAB : cmShortCond isJ0 A B)
    (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) :
    toQbarPointNF L A B (cmEndoEquiv isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃) P) =
      cmQbarEndo isJ0 hI_L hω₃ hAB (toQbarPointNF L A B P) := by
  let h_eqL : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L =
      (shortWeierstrassCurve (A : L) (B : L)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  let h_eqQ : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  cases P with
  | zero =>
    change toQbarPointNF L A B (cmEndoEquiv isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃) 0) =
      cmQbarEndo isJ0 hI_L hω₃ hAB (toQbarPointNF L A B 0)
    rw [map_zero, map_zero, map_zero]
  | some x y hns =>
    obtain ⟨hnsL', hφL⟩ := cmEndoEquiv_some_x_y isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃) x y hns
    rw [hφL]
    have hns_bcL : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L).Nonsingular
        x y := h_eqL.symm ▸ hns
    have hns_bcL' : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L).Nonsingular
        (if isJ0 then cmZeta isJ0 hI_L ω₃ * x else -x)
        (if isJ0 then y else cmZeta isJ0 hI_L ω₃ * y) := h_eqL.symm ▸ hnsL'
    have hlhs : toQbarPointNF L A B
        (Point.some (if isJ0 then cmZeta isJ0 hI_L ω₃ * x else -x)
          (if isJ0 then y else cmZeta isJ0 hI_L ω₃ * y) hnsL') =
        Point.map (inclQbar L) (Point.some _ _ hns_bcL') := by
      dsimp [toQbarPointNF]
      rw [affineCurveEqPointEquiv_symm_some_apply h_eqL _ _ hnsL' hns_bcL']
    have hrhs_in : toQbarPointNF L A B (Point.some x y hns) =
        Point.map (inclQbar L) (Point.some x y hns_bcL) := by
      dsimp [toQbarPointNF]
      rw [affineCurveEqPointEquiv_symm_some_apply h_eqL x y hns hns_bcL]
    rw [hlhs, hrhs_in, Point.map_some, Point.map_some]
    have hns_qb : (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine.Nonsingular
        (inclQbar L x) (inclQbar L y) :=
      shortNonsingular_map (inclQbar L).toRingHom hns
    obtain ⟨hns_qb', hφQ⟩ := cmEndoEquiv_some_x_y isJ0 hAB (cmQbarZeta_quad isJ0 hI_L hω₃)
      (inclQbar L x) (inclQbar L y) hns_qb
    dsimp [cmQbarEndo]
    rw [affineCurveEqPointEquiv_some_apply h_eqQ _ _ _ hns_qb, hφQ,
      affineCurveEqPointEquiv_symm_some_apply h_eqQ _ _ hns_qb' (h_eqQ.symm ▸ hns_qb')]
    congr 1 <;> (cases isJ0 <;> simp)

theorem point_map_cmQbarEndo (isJ0 : Bool) {L : IntermediateField ℚ ℂ} [NumberField L]
    (hI_L : I ∈ L) {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0)
    {A B : ℤ} (hAB : cmShortCond isJ0 A B) (g : GK L)
    (Q : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point) :
    Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) (g : GQ).toAlgHom
        (cmQbarEndo isJ0 hI_L hω₃ hAB Q) =
      cmQbarEndo isJ0 hI_L hω₃ hAB
        (Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) (g : GQ).toAlgHom Q) := by
  let h_eqQ : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  set ζ_qb : qbar := inclQbar L (cmZeta isJ0 hI_L ω₃)
  have hg_ζ' : (g : GQ) (inclQbar L (cmZeta isJ0 hI_L ω₃)) = inclQbar L (cmZeta isJ0 hI_L ω₃) :=
    apply_inclQbar L g (cmZeta isJ0 hI_L ω₃)
  cases Q with
  | zero =>
    change Point.map (g : GQ).toAlgHom (cmQbarEndo isJ0 hI_L hω₃ hAB 0) =
      cmQbarEndo isJ0 hI_L hω₃ hAB (Point.map (g : GQ).toAlgHom 0)
    rw [map_zero, Point.map_zero, map_zero]
  | some x y hns =>
    have hns_s : (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine.Nonsingular x y :=
      h_eqQ ▸ hns
    obtain ⟨hns_s', hφ₁⟩ := cmEndoEquiv_some_x_y isJ0 hAB (cmQbarZeta_quad isJ0 hI_L hω₃)
      x y hns_s
    have hns_gs : (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine.Nonsingular
        ((g : GQ).toAlgHom x) ((g : GQ).toAlgHom y) :=
      shortNonsingular_map (g : GQ).toAlgHom.toRingHom hns_s
    have hns_g : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Nonsingular
        ((g : GQ).toAlgHom x) ((g : GQ).toAlgHom y) := h_eqQ.symm ▸ hns_gs
    obtain ⟨hns_gs', hφ₂⟩ := cmEndoEquiv_some_x_y isJ0 hAB (cmQbarZeta_quad isJ0 hI_L hω₃)
      ((g : GQ).toAlgHom x) ((g : GQ).toAlgHom y) hns_gs
    dsimp [cmQbarEndo]
    rw [affineCurveEqPointEquiv_some_apply h_eqQ x y hns hns_s, hφ₁,
      affineCurveEqPointEquiv_symm_some_apply h_eqQ _ _ hns_s' (h_eqQ.symm ▸ hns_s'),
      Point.map_some, Point.map_some,
      affineCurveEqPointEquiv_some_apply h_eqQ _ _ _ hns_gs, hφ₂,
      affineCurveEqPointEquiv_symm_some_apply h_eqQ _ _ hns_gs' (h_eqQ.symm ▸ hns_gs')]
    congr 1 <;> (cases isJ0 <;> simp [hg_ζ'])

theorem cmQbarEndo_quad (isJ0 : Bool) {L : IntermediateField ℚ ℂ} [NumberField L]
    (hI_L : I ∈ L) {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0)
    {A B : ℤ} [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hAB : cmShortCond isJ0 A B)
    (Q : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point) :
    let φ := cmQbarEndo isJ0 hI_L hω₃ hAB
    φ (φ Q) - cmTrace isJ0 • φ Q + Q = 0 := by
  intro φ
  let h_eqW : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).baseChange qbar =
      shortWeierstrassCurve (A : qbar) (B : qbar) := by
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, shortWeierstrassCurve]
  let _ : (shortWeierstrassCurve (A : qbar) (B : qbar)).IsElliptic :=
    h_eqW ▸ inferInstanceAs ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).baseChange qbar).IsElliptic
  let h_eqQ : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  let eqv := affineCurveEqPointEquiv h_eqQ
  let ψ := cmEndoEquiv isJ0 hAB (cmQbarZeta_quad isJ0 hI_L hω₃)
  have h1 : φ Q = eqv.symm (ψ (eqv Q)) := rfl
  have h2 : φ (φ Q) = eqv.symm (ψ (ψ (eqv Q))) := by
    change eqv.symm (ψ (eqv (eqv.symm (ψ (eqv Q))))) = _
    rw [eqv.apply_symm_apply]
  rw [h2, h1]
  have hq := congrArg eqv.symm (cmEndoEquiv_quad isJ0 hAB (cmQbarZeta_quad isJ0 hI_L hω₃) (eqv Q))
  simpa only [map_add, map_sub, map_zsmul, eqv.symm_apply_apply, map_zero] using hq


set_option maxHeartbeats 1400000 in
/-- **Cartan-Field Bashmakov–Sah Arbitrary-Level Kummer Target Realization Over `GK L`**:
On a `j ∈ {0, 1728}` CM curve over any Galois number field `L ⊇ ℚ(i, ω₃)` and any tuple
`B_pts : Fin R_CM → E_L.toAffine.Point` (`0 < R_CM`) satisfying modulo-`ℓ` `𝔽_ℓ[ζ]`-independence
`hB_cm_mod` in `E(L) / ℓ E(L)` (which holds at all primes `ℓ` above the Mordell–Weil index cutoff
when `cmDouble φ_L B_pts` is `ℤ`-linearly independent), realizes arbitrary torsion-shift tuples
`target : Fin R_CM → (Fin 2 → ZMod (ellLvl ℓ n))` at all levels `ellLvl ℓ n = ℓ ^ (n + 1)` inside
`ker(ρ_{E, ellLvl ℓ n}) ≤ GK L` using only a single non-scalar Cartan element `σ_ns ∈ GK L`
(`ρ₀(σ_ns) = c_ns I₂ + d_ns J₀`, `d_ns ≠ 0`) and a `-I₂` power tower `σ₁ ^ (ℓ ^ n) ∈ GK L`. -/
theorem bashmakov_sah_cm_target_exists_nf
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (hI_L : I ∈ L) {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0)
    (isJ0 : Bool) {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hAB : cmShortCond isJ0 A B)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {R_CM : ℕ} (hR : 0 < R_CM)
    {B_pts : Fin R_CM → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (D : ∀ a : Fin R_CM, AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ (B_pts a))
    {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero ℓ] (hℓ7 : 7 ≤ ℓ)
    (hℓ_congr : if isJ0 then ℓ % 3 = 2 else ℓ % 4 = 3)
    (hB_cm_mod : ∀ (c d : Fin R_CM → ZMod ℓ)
        (R_L : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point),
        ∑ a : Fin R_CM,
          ((c a).val • B_pts a +
            (d a).val • cmEndoEquiv isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃) (B_pts a)) =
          ℓ • R_L → c = 0 ∧ d = 0)
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_an_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = (D ⟨0, hR⟩).torsionHom (ellLvl ℓ n))
    (J₀ : Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (hJ₀_spec : ∀ v : Fin 2 → ZMod ℓ,
      (Ψ_an 0 (J₀.mulVec v)).1 = cmQbarEndo isJ0 hI_L hω₃ hAB (Ψ_an 0 v).1)
    (hJ₀_quad : J₀ * J₀ = (cmTrace isJ0 : ZMod ℓ) • J₀ - 1)
    (σ_ns : GK L) (c_ns d_ns : ZMod ℓ) (hd_ns : d_ns ≠ 0)
    (hσ_ns_rep : (galoisTorsionRep (Ψ_an 0) (σ_ns : GQ)).val = c_ns • 1 + d_ns • J₀)
    (hrep_compat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ₁ : GK L)
    (hσ₁_pow_negI : ∀ n : ℕ,
      (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK L) : GQ)).val = -1) :
    ∀ (n : ℕ) (target : Fin R_CM → (Fin 2 → ZMod (ellLvl ℓ n))),
      ∃ h : GK L,
        (∀ T ∈ torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n),
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
            (h : GQ).toAlgHom T = T) ∧
        (∀ a : Fin R_CM,
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (h : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
            (D a).divPt (ellLvl ℓ n) + (Ψ_an n (target a)).1) := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let D₀ := D ⟨0, hR⟩
  let φ_L := cmEndoEquiv isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃)
  let φ_qb := cmQbarEndo isJ0 hI_L hω₃ hAB
  have hΨ_apply : ∀ (m : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ m)),
      Ψ_an m v = D₀.torsionHom (ellLvl ℓ m) v :=
    fun m v ↦ DFunLike.congr_fun (hΨ_an_hom m) v
  let H_sub : ∀ n : ℕ, Subgroup (GK L) := fun n ↦
    ((galoisTorsionRep (Ψ_an n)).comp (GK L).subtype).ker
  have hdiv_shift_tors : ∀ (n : ℕ) (g : GK L) (i : Fin R_CM),
      Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n) ∈
      torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
    intro n g i
    change (ellLvl ℓ n) • (Point.map (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) -
      (D i).divPt (ellLvl ℓ n)) = 0
    have h1 : (ellLvl ℓ n) • Point.map (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (ellLvl ℓ n) • (D i).divPt (ellLvl ℓ n) := by
      rw [← map_nsmul, (D i).nsmul_divPt, point_map_toQbarPointNF L A B g (B_pts i)]
    have hsub_add : Point.map (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (Point.map (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) - (D i).divPt (ellLvl ℓ n)) +
          (D i).divPt (ellLvl ℓ n) := by abel
    have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsub_add
    rw [nsmul_add, h1] at h2
    exact add_right_cancel (h2.symm.trans (zero_add _).symm)
  let kumVec : ∀ (n : ℕ), GK L → Fin R_CM → (Fin 2 → ZMod (ellLvl ℓ n)) :=
    fun n g i ↦
      (Ψ_an n).symm ⟨Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n), hdiv_shift_tors n g i⟩
  have hkumVec_spec : ∀ (n : ℕ) (g : GK L) (i : Fin R_CM),
      Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n g i)).1 := by
    intro n g i
    dsimp [kumVec]; rw [(Ψ_an n).apply_symm_apply]; dsimp; abel
  have hH_fix_tors : ∀ (n : ℕ) {h : GK L}, h ∈ H_sub n →
      ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n),
        Point.map (W' := E.toAffine) (h : GQ).toAlgHom T = T := by
    intro n h hh T hT
    obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
    have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
    rw [← hv1]
    apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (h : GQ) v v).mp
    have hrep1 : galoisTorsionRep (Ψ_an n) (h : GQ) = 1 := hh
    rw [hrep1]; simp
  have hH_desc : ∀ {k m : ℕ}, k ≤ m → ∀ {g : GK L}, g ∈ H_sub m → g ∈ H_sub k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun hg ↦ hg
    | succ m _ ihm =>
      intro g hg
      apply ihm
      change galoisTorsionRep (Ψ_an m) (g : GQ) = 1
      apply Units.ext
      rw [← hrep_compat (g : GQ) m]
      have hm1 : (galoisTorsionRep (Ψ_an (m + 1)) (g : GQ)).val = 1 :=
        congrArg Units.val (hg : galoisTorsionRep (Ψ_an (m + 1)) (g : GQ) = 1)
      rw [hm1]
      ext a' b'
      let φ := ZMod.castHom (ellLvl_dvd_succ ℓ m) (ZMod (ellLvl ℓ m))
      change φ ((1 : Matrix (Fin 2) (Fin 2) _) a' b') = (1 : Matrix (Fin 2) (Fin 2) _) a' b'
      by_cases hab : a' = b'
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
  have hH_le_0 : ∀ (n : ℕ) {h : GK L}, h ∈ H_sub n → h ∈ H_sub 0 :=
    fun n _ hh ↦ hH_desc (Nat.zero_le n) hh
  have hkumVec_cocycle : ∀ (n : ℕ) (g₁' g₂' : GK L) (i : Fin R_CM),
      kumVec n (g₁' * g₂') i =
        kumVec n g₁' i +
          (galoisTorsionRep (Ψ_an n) (g₁' : GQ)).val.mulVec (kumVec n g₂' i) := by
    intro n g₁' g₂' i
    apply (Ψ_an n).injective
    apply Subtype.ext
    rw [map_add, AddSubgroup.coe_add]
    have hact : Point.map (W' := E.toAffine) ((g₁' * g₂' : GK L) : GQ).toAlgHom
        ((D i).divPt (ellLvl ℓ n)) =
        Point.map (g₁' : GQ).toAlgHom
          (Point.map (g₂' : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n))) := by
      set P₀ := (D i).divPt (ellLvl ℓ n)
      cases P₀ with
      | zero =>
        change Point.map ((g₁' * g₂' : GK L) : GQ).toAlgHom 0 =
          Point.map (g₁' : GQ).toAlgHom (Point.map (g₂' : GQ).toAlgHom 0)
        rw [Point.map_zero, Point.map_zero, Point.map_zero]
      | some x y hns =>
        rw [Point.map_some, Point.map_some, Point.map_some]; rfl
    have hmv : Point.map (g₁' : GQ).toAlgHom (Ψ_an n (kumVec n g₂' i)).1 =
        (Ψ_an n ((galoisTorsionRep (Ψ_an n) (g₁' : GQ)).val.mulVec (kumVec n g₂' i))).1 :=
      (galoisTorsionRep_mulVec_iff (Ψ_an n) (g₁' : GQ) (kumVec n g₂' i) _).mp rfl
    have h1 := hkumVec_spec n (g₁' * g₂') i
    rw [hact, hkumVec_spec n g₂' i, map_add, hkumVec_spec n g₁' i, hmv] at h1
    calc (Ψ_an n (kumVec n (g₁' * g₂') i)).1
        = ((D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n (g₁' * g₂') i)).1) -
            (D i).divPt (ellLvl ℓ n) := by abel
      _ = ((D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n g₁' i)).1 +
            (Ψ_an n ((galoisTorsionRep (Ψ_an n) (g₁' : GQ)).val.mulVec (kumVec n g₂' i))).1) -
            (D i).divPt (ellLvl ℓ n) := by rw [← h1]
      _ = _ := by abel
  have hkumVec_H_add : ∀ (n : ℕ) {h₁ : GK L} (h₂ : GK L), h₁ ∈ H_sub n →
      kumVec n (h₁ * h₂) = kumVec n h₁ + kumVec n h₂ := by
    intro n h₁ h₂ hh₁
    ext i j
    have hc := hkumVec_cocycle n h₁ h₂ i
    have hr1 : (galoisTorsionRep (Ψ_an n) (h₁ : GQ)).val = 1 :=
      congrArg Units.val (hh₁ : galoisTorsionRep (Ψ_an n) (h₁ : GQ) = 1)
    rw [hr1, Matrix.one_mulVec] at hc
    exact congrFun hc j
  have hkumVec_one : ∀ n : ℕ, kumVec n 1 = 0 := by
    intro n
    have h := hkumVec_H_add n 1 (H_sub n).one_mem
    rw [mul_one] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  have hkumVec_H_pow : ∀ (n : ℕ) {h : GK L}, h ∈ H_sub n → ∀ m : ℕ,
      kumVec n (h ^ m) = m • kumVec n h := by
    intro n h hh m
    induction m with
    | zero => rw [pow_zero, zero_nsmul, hkumVec_one]
    | succ m ihm => rw [pow_succ', hkumVec_H_add n (h ^ m) hh, ihm, succ_nsmul']
  have hkumVec_compat : ∀ (n : ℕ) (g : GK L) (i : Fin R_CM) (j : Fin 2),
      (kumVec (n + 1) g i j).cast = kumVec n g i j := by
    intro n g i j
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    have hhi := congrArg (fun P ↦ ℓ • P) (hkumVec_spec (n + 1) g i)
    have hdiv_lo : ℓ • (D i).divPt (ellLvl ℓ (n + 1)) = (D i).divPt (ellLvl ℓ n) := by
      have h1 := (D i).div_nsmul_divPt hdvd
      rwa [hquot] at h1
    have htors_lo : ℓ • (Ψ_an (n + 1) (kumVec (n + 1) g i)).1 =
        (Ψ_an n (fun b ↦ (kumVec (n + 1) g i b).cast)).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd (kumVec (n + 1) g i)
      rw [hquot] at h1
      rwa [hΨ_apply (n + 1), hΨ_apply n]
    rw [← map_nsmul, nsmul_add, hdiv_lo, htors_lo, hkumVec_spec n g i] at hhi
    have heq_pt : (Ψ_an n (kumVec n g i)).1 =
        (Ψ_an n (fun b ↦ (kumVec (n + 1) g i b).cast)).1 :=
      add_left_cancel hhi
    have heq_vec : kumVec n g i = fun b ↦ (kumVec (n + 1) g i b).cast :=
      (Ψ_an n).injective (Subtype.ext heq_pt)
    exact (congrFun heq_vec j).symm
  have hsurj_level0 : ∀ n : ℕ,
      ∀ target : Fin R_CM → (Fin 2 → ZMod ℓ), ∃ h ∈ H_sub n, kumVec 0 h = target := by
    intro n
    let W_n : Submodule (ZMod ℓ) (Fin R_CM → Fin 2 → ZMod ℓ) :=
      { carrier := kumVec 0 '' (H_sub n : Set (GK L))
        zero_mem' := ⟨1, (H_sub n).one_mem, hkumVec_one 0⟩
        add_mem' := by
          rintro _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
          exact ⟨h₁ * h₂, (H_sub n).mul_mem hh₁ hh₂,
            hkumVec_H_add 0 h₂ (hH_le_0 n hh₁)⟩
        smul_mem' := by
          rintro c _ ⟨h, hh, rfl⟩
          refine ⟨h ^ c.val, (H_sub n).pow_mem hh c.val, ?_⟩
          rw [hkumVec_H_pow 0 (hH_le_0 n hh) c.val]
          ext i j
          simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] }
    have hW_J₀ : ∀ {w : Fin R_CM → Fin 2 → ZMod ℓ}, w ∈ W_n →
        (fun i ↦ J₀.mulVec (w i)) ∈ W_n := by
      rintro _ ⟨h, hh, rfl⟩
      have hconj_mem : σ_ns * h * σ_ns⁻¹ ∈ H_sub n := by
        change galoisTorsionRep (Ψ_an n) (((σ_ns * h * σ_ns⁻¹ : GK L) : GQ)) = 1
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv]
        have hh1 : galoisTorsionRep (Ψ_an n) (h : GQ) = 1 := hh
        rw [hh1, mul_one, mul_inv_cancel]
      have hconj_W : (fun i ↦ (c_ns • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) + d_ns • J₀).mulVec
          (kumVec 0 h i)) ∈ W_n := by
        refine ⟨σ_ns * h * σ_ns⁻¹, hconj_mem, ?_⟩
        ext i j
        have hc1 := hkumVec_cocycle 0 (σ_ns * h) (σ_ns⁻¹) i
        have hc2 := hkumVec_cocycle 0 σ_ns h i
        have hh0 : (galoisTorsionRep (Ψ_an 0) (h : GQ)).val = 1 :=
          congrArg Units.val (hH_le_0 n hh : galoisTorsionRep (Ψ_an 0) (h : GQ) = 1)
        have hc_inv := hkumVec_cocycle 0 σ_ns (σ_ns⁻¹) i
        rw [mul_inv_cancel, hkumVec_one 0] at hc_inv
        have hsum0 : kumVec 0 σ_ns i +
            (galoisTorsionRep (Ψ_an 0) (σ_ns : GQ)).val.mulVec (kumVec 0 (σ_ns⁻¹) i) = 0 :=
          hc_inv.symm
        rw [Subgroup.coe_mul, map_mul, Units.val_mul, hh0, Matrix.mul_one, hc2,
          add_right_comm, hsum0, zero_add, hσ_ns_rep] at hc1
        exact congrFun hc1 j
      have hw_mem : kumVec 0 h ∈ W_n := ⟨h, hh, rfl⟩
      have hlin := W_n.smul_mem d_ns⁻¹ (W_n.sub_mem hconj_W (W_n.smul_mem c_ns hw_mem))
      have heq_fn :
          d_ns⁻¹ • ((fun i ↦ (c_ns • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) + d_ns • J₀).mulVec
            (kumVec 0 h i)) - c_ns • kumVec 0 h) =
          (fun i ↦ J₀.mulVec (kumVec 0 h i)) := by
        ext i b
        simp only [Pi.smul_apply, Pi.sub_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, smul_eq_mul]
        calc d_ns⁻¹ * (c_ns * kumVec 0 h i b + d_ns * (J₀.mulVec (kumVec 0 h i) b) -
                c_ns * kumVec 0 h i b)
            = (d_ns⁻¹ * d_ns) * (J₀.mulVec (kumVec 0 h i) b) := by ring
          _ = J₀.mulVec (kumVec 0 h i) b := by rw [inv_mul_cancel₀ hd_ns, one_mul]
      rwa [heq_fn] at hlin
    suffices htop : W_n = ⊤ by
      intro target
      have hmem : target ∈ W_n := by rw [htop]; exact Submodule.mem_top
      exact hmem
    by_contra hne_top
    have hnt : Nontrivial ((Fin R_CM → Fin 2 → ZMod ℓ) ⧸ W_n) :=
      Submodule.Quotient.nontrivial_iff.mpr hne_top
    obtain ⟨x_q, hx_q⟩ := exists_ne (0 : (Fin R_CM → Fin 2 → ZMod ℓ) ⧸ W_n)
    let b_q := Module.Free.chooseBasis (ZMod ℓ) ((Fin R_CM → Fin 2 → ZMod ℓ) ⧸ W_n)
    have hrepr_ne0 : b_q.repr x_q ≠ 0 := fun h0 ↦
      hx_q (b_q.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr_ne0
    let φ_quot : ((Fin R_CM → Fin 2 → ZMod ℓ) ⧸ W_n) →ₗ[ZMod ℓ] ZMod ℓ :=
      (Finsupp.lapply idx).comp b_q.repr.toLinearMap
    let φ_lin : (Fin R_CM → Fin 2 → ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := φ_quot.comp (Submodule.mkQ W_n)
    obtain ⟨v₀, hv₀_mk⟩ := Submodule.Quotient.mk_surjective W_n x_q
    have hφ_v₀ : φ_lin v₀ ≠ 0 := by
      change (b_q.repr (Submodule.Quotient.mk v₀)) idx ≠ 0
      rw [hv₀_mk]; exact hidx
    have hφ_W : ∀ w ∈ W_n, φ_lin w = 0 := by
      intro w hw
      change φ_quot (Submodule.Quotient.mk w) = 0
      rw [(Submodule.Quotient.mk_eq_zero W_n).mpr hw, map_zero]
    have h10_ne : J₀ 1 0 ≠ 0 := cmMat_zmod_entry10_ne_zero isJ0 hℓ7 hℓ_congr hJ₀_quad
    let e₀ : Fin 2 → ZMod ℓ := ![1, 0]
    let e₁ : Fin 2 → ZMod ℓ := J₀.mulVec e₀
    let coord1 (v : Fin 2 → ZMod ℓ) : ZMod ℓ := v 1 * (J₀ 1 0)⁻¹
    let coord0 (v : Fin 2 → ZMod ℓ) : ZMod ℓ := v 0 - coord1 v * J₀ 0 0
    have hv_decomp : ∀ v : Fin 2 → ZMod ℓ, coord0 v • e₀ + coord1 v • e₁ = v := by
      intro v
      ext b
      fin_cases b
      · dsimp [coord0, coord1, e₀, e₁]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · dsimp [coord0, coord1, e₀, e₁]
        simp only [Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, zero_add, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, mul_one, add_zero]
        rw [mul_assoc, inv_mul_cancel₀ h10_ne, mul_one]
    have hJ_e₁ : J₀.mulVec e₁ = (-1 : ZMod ℓ) • e₀ + (cmTrace isJ0 : ZMod ℓ) • e₁ := by
      dsimp [e₁]
      rw [Matrix.mulVec_mulVec, hJ₀_quad, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      ext b; simp; ring
    have hJ_decomp : ∀ v : Fin 2 → ZMod ℓ,
        J₀.mulVec v =
          (-coord1 v) • e₀ + (coord0 v + (cmTrace isJ0 : ZMod ℓ) * coord1 v) • e₁ := by
      intro v
      conv_lhs => rw [← hv_decomp v]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hJ_e₁]
      change coord0 v • e₁ + coord1 v • ((-1 : ZMod ℓ) • e₀ + (cmTrace isJ0 : ZMod ℓ) • e₁) = _
      ext b; simp; ring
    let e_cm0 (a : Fin R_CM) : Fin R_CM → Fin 2 → ZMod ℓ :=
      fun a' ↦ if a' = a then e₀ else 0
    let e_cm1 (a : Fin R_CM) : Fin R_CM → Fin 2 → ZMod ℓ :=
      fun a' ↦ if a' = a then e₁ else 0
    let p_c (a : Fin R_CM) : ZMod ℓ := φ_lin (e_cm0 a)
    let q_c (a : Fin R_CM) : ZMod ℓ := φ_lin (e_cm1 a)
    have hw_expand : ∀ w : Fin R_CM → Fin 2 → ZMod ℓ,
        w = ∑ a : Fin R_CM, (coord0 (w a) • e_cm0 a + coord1 (w a) • e_cm1 a) := by
      intro w
      ext a b
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single a]
      · dsimp [e_cm0, e_cm1]; simp only [↓reduceIte]
        exact (congrFun (hv_decomp (w a)) b).symm
      · intro a' _ ha'; simp [e_cm0, e_cm1, ha'.symm]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hφ_expand : ∀ w : Fin R_CM → Fin 2 → ZMod ℓ,
        φ_lin w = ∑ a : Fin R_CM, (p_c a * coord0 (w a) + q_c a * coord1 (w a)) := by
      intro w
      conv_lhs => rw [hw_expand w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (coord0 (w a)),
        mul_comm (coord1 (w a))]
    have hφ_J_expand : ∀ w : Fin R_CM → Fin 2 → ZMod ℓ,
        φ_lin (fun a ↦ J₀.mulVec (w a)) =
          ∑ a : Fin R_CM,
            (q_c a * coord0 (w a) +
              ((cmTrace isJ0 : ZMod ℓ) * q_c a - p_c a) * coord1 (w a)) := by
      intro w
      have hJw_eq : (fun a ↦ J₀.mulVec (w a)) =
          ∑ a : Fin R_CM,
            ((-coord1 (w a)) • e_cm0 a +
              (coord0 (w a) + (cmTrace isJ0 : ZMod ℓ) * coord1 (w a)) • e_cm1 a) := by
        ext a b
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single a]
        · dsimp [e_cm0, e_cm1]; simp only [↓reduceIte]
          exact congrFun (hJ_decomp (w a)) b
        · intro a' _ ha'; simp [e_cm0, e_cm1, ha'.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [hJw_eq, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change (-coord1 (w a)) * p_c a +
        (coord0 (w a) + (cmTrace isJ0 : ZMod ℓ) * coord1 (w a)) * q_c a = _
      ring
    let c : Fin R_CM → ZMod ℓ := p_c
    let d : Fin R_CM → ZMod ℓ := fun a ↦ -q_c a
    have hcd_ne0 : c ≠ 0 ∨ d ≠ 0 := by
      by_contra hboth
      rw [not_or, Classical.not_not, Classical.not_not] at hboth
      apply hφ_v₀
      rw [hφ_expand]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hp0 : p_c a = 0 := congrFun hboth.1 a
      have hq0 : q_c a = 0 := neg_eq_zero.mp (congrFun hboth.2 a)
      rw [hp0, hq0, zero_mul, zero_mul, add_zero]
    have hcd_orth : ∀ w ∈ W_n,
        ∑ a : Fin R_CM, (c a • w a + d a • J₀.mulVec (w a)) = 0 := by
      intro w hw
      have hL₁ := (hφ_W w hw).symm.trans (hφ_expand w)
      have hL₂ := (hφ_W _ (hW_J₀ hw)).symm.trans (hφ_J_expand w)
      have hsum_decomp :
          ∑ a : Fin R_CM, (c a • w a + d a • J₀.mulVec (w a)) =
            (∑ a : Fin R_CM, (p_c a * coord0 (w a) + q_c a * coord1 (w a))) • e₀ -
              (∑ a : Fin R_CM,
                (q_c a * coord0 (w a) +
                  ((cmTrace isJ0 : ZMod ℓ) * q_c a - p_c a) * coord1 (w a))) • e₁ := by
        ext b
        simp only [Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hw_b := congrFun (hv_decomp (w a)) b
        have hJw_b := congrFun (hJ_decomp (w a)) b
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw_b hJw_b
        rw [← hw_b, hJw_b]
        dsimp [c, d]; ring
      rw [hsum_decomp, ← hL₁, ← hL₂, zero_smul, zero_smul, sub_self]
    set P_cd : (Affine.baseChange E.toAffine qbar).Point :=
      ∑ a : Fin R_CM, ((c a).val • (D a).divPt ℓ + (d a).val • φ_qb ((D a).divPt ℓ))
    have hℓ_Pcd : ℓ • P_cd =
        toQbarPointNF L A B
          (∑ a : Fin R_CM, ((c a).val • B_pts a + (d a).val • φ_L (B_pts a))) := by
      dsimp [P_cd]
      rw [Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [nsmul_add, map_add, ← mul_nsmul', mul_comm ℓ (c a).val, mul_nsmul',
        (D a).nsmul_divPt, map_nsmul, ← mul_nsmul', mul_comm ℓ (d a).val, mul_nsmul',
        ← map_nsmul φ_qb, (D a).nsmul_divPt, map_nsmul,
        toQbarPointNF_cmEndoEquiv isJ0 hI_L hω₃ hAB (B_pts a)]
    have hPcd_H_fixed : ∀ {h : GK L}, h ∈ H_sub n →
        Point.map (W' := E.toAffine) (h : GQ).toAlgHom P_cd = P_cd := by
      intro h hh
      dsimp [P_cd]
      rw [map_sum]
      have hdiff : (∑ a : Fin R_CM,
          Point.map (W' := E.toAffine) (h : GQ).toAlgHom
            ((c a).val • (D a).divPt ℓ + (d a).val • φ_qb ((D a).divPt ℓ))) =
          P_cd + (Ψ_an 0 (∑ a : Fin R_CM,
            (c a • kumVec 0 h a + d a • J₀.mulVec (kumVec 0 h a)))).1 := by
        have hsmul_eq :
            (∑ a : Fin R_CM, (c a • kumVec 0 h a + d a • J₀.mulVec (kumVec 0 h a))) =
              ∑ a : Fin R_CM,
                ((c a).val • kumVec 0 h a + (d a).val • J₀.mulVec (kumVec 0 h a)) := by
          have hzv : ∀ (z : ZMod ℓ) (w : Fin 2 → ZMod ℓ), z • w = z.val • w := by
            intro z w; ext b; simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hzv (c a), hzv (d a)]
        have hcoe_sum :
            (Ψ_an 0 (∑ a : Fin R_CM,
              (c a • kumVec 0 h a + d a • J₀.mulVec (kumVec 0 h a)))).1 =
              ∑ a : Fin R_CM,
                ((c a).val • (Ψ_an 0 (kumVec 0 h a)).1 +
                  (d a).val • (Ψ_an 0 (J₀.mulVec (kumVec 0 h a))).1) := by
          let subHom := (torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ).subtype
          change subHom
            (Ψ_an 0 (∑ a : Fin R_CM,
              (c a • kumVec 0 h a + d a • J₀.mulVec (kumVec 0 h a)))) = _
          rw [hsmul_eq, map_sum (Ψ_an 0), map_sum subHom]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_add, map_add subHom, map_nsmul, map_nsmul subHom,
            map_nsmul, map_nsmul subHom]
          rfl
        dsimp [P_cd]
        rw [hcoe_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_add, map_nsmul, map_nsmul, point_map_cmQbarEndo isJ0 hI_L hω₃ hAB h,
          hkumVec_spec 0 h a, map_add φ_qb, ← hJ₀_spec (kumVec 0 h a), nsmul_add, nsmul_add]
        abel
      rw [hdiff, hcd_orth (kumVec 0 h) ⟨h, hh, rfl⟩, map_zero, AddSubgroup.coe_zero, add_zero]
    set σ_n : GK L := σ₁ ^ (ℓ ^ n)
    have hσ_n_negI_n : (galoisTorsionRep (Ψ_an n) (σ_n : GQ)).val = -1 := hσ₁_pow_negI n
    have hσ_n_negI_0 : (galoisTorsionRep (Ψ_an 0) (σ_n : GQ)).val = -1 := by
      have hdesc : ∀ k : ℕ,
          (galoisTorsionRep (Ψ_an k) (σ_n : GQ)).val = -1 →
          (galoisTorsionRep (Ψ_an 0) (σ_n : GQ)).val = -1 := by
        intro k
        induction k with
        | zero => exact id
        | succ k ih =>
          intro hk1
          apply ih
          rw [← hrep_compat (σ_n : GQ) k, hk1]
          ext a' b'
          let φ := ZMod.castHom (ellLvl_dvd_succ ℓ k) (ZMod (ellLvl ℓ k))
          change φ ((-1 : Matrix (Fin 2) (Fin 2) _) a' b') = (-1 : Matrix (Fin 2) (Fin 2) _) a' b'
          by_cases hab : a' = b' <;> simp [hab]
      exact hdesc n hσ_n_negI_n
    have hσ_n_act_tors0 : ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ,
        Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom T = -T := by
      intro T hT
      obtain ⟨v, hv⟩ := (Ψ_an 0).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an 0 v).1 = T := congrArg Subtype.val hv
      have hneg1 : (Ψ_an 0 (-v)).1 = -(Ψ_an 0 v).1 := by rw [map_neg, AddSubgroup.coe_neg]
      rw [← hv1, ← hneg1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) (σ_n : GQ) v (-v)).mp
      rw [hσ_n_negI_0]; ext b; fin_cases b <;> simp
    have hPcd_shift_tors : ∀ g : GK L,
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_cd - P_cd ∈
          torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ := by
      intro g
      change ℓ • (Point.map (g : GQ).toAlgHom P_cd - P_cd) = 0
      have h1 : ℓ • Point.map (g : GQ).toAlgHom P_cd = ℓ • P_cd := by
        rw [← map_nsmul, hℓ_Pcd, point_map_toQbarPointNF L A B g _]
      have hsub_add : Point.map (g : GQ).toAlgHom P_cd =
          (Point.map (g : GQ).toAlgHom P_cd - P_cd) + P_cd := by abel
      have h2 := congrArg (fun X ↦ ℓ • X) hsub_add
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    set m_half : ℕ := (ℓ + 1) / 2
    have hm_half_eq : 2 * m_half = ℓ + 1 := by
      have hodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hodd
      dsimp [m_half]; omega
    set T₁ : (Affine.baseChange E.toAffine qbar).Point :=
      Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom P_cd - P_cd
    have hT₁_tors : T₁ ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
      hPcd_shift_tors σ_n
    set R₀ : (Affine.baseChange E.toAffine qbar).Point := P_cd + m_half • T₁
    have hℓ_R₀ : ℓ • R₀ =
        toQbarPointNF L A B
          (∑ a : Fin R_CM, ((c a).val • B_pts a + (d a).val • φ_L (B_pts a))) := by
      dsimp [R₀]
      have hℓ_T₁ : ℓ • T₁ = 0 := hT₁_tors
      rw [nsmul_add, ← mul_nsmul', mul_comm, mul_nsmul', hℓ_T₁, smul_zero, add_zero, hℓ_Pcd]
    have hR₀_GK_fixed : ∀ g : GK L,
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom R₀ = R₀ := by
      intro g
      set h_g : GK L := g * σ_n * g⁻¹ * σ_n⁻¹
      have hh_g_mem : h_g ∈ H_sub n := by
        change galoisTorsionRep (Ψ_an n) (h_g : GQ) = 1
        apply Units.ext
        dsimp [h_g]
        rw [map_mul, map_mul, map_mul, map_inv, map_inv,
          Units.val_mul, Units.val_mul, Units.val_mul]
        have hinv_σ : ((galoisTorsionRep (Ψ_an n) (σ_n : GQ))⁻¹).val = -1 := by
          have hsq : galoisTorsionRep (Ψ_an n) (σ_n : GQ) *
              galoisTorsionRep (Ψ_an n) (σ_n : GQ) = 1 :=
            Units.ext (by rw [Units.val_mul, hσ_n_negI_n, neg_mul_neg, one_mul, Units.val_one])
          rw [inv_eq_of_mul_eq_one_right hsq, hσ_n_negI_n]
        rw [hσ_n_negI_n, hinv_σ]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hmul_rel : g * σ_n = h_g * (σ_n * g) := by dsimp [h_g]; group
      have hact_comp : ∀ (u v : GK L) (P : (Affine.baseChange E.toAffine qbar).Point),
          Point.map (W' := E.toAffine) ((u * v : GK L) : GQ).toAlgHom P =
            Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom P) := by
        intro u v P
        cases P with
        | zero =>
          change Point.map ((u * v : GK L) : GQ).toAlgHom 0 =
            Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom 0)
          rw [Point.map_zero, Point.map_zero, Point.map_zero]
        | some x y hns => rw [Point.map_some, Point.map_some, Point.map_some]; rfl
      set U_g := Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_cd - P_cd
      have hUg_tors : U_g ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
        hPcd_shift_tors g
      have hg_Pcd : Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_cd = P_cd + U_g := by
        dsimp [U_g]; abel
      have hσn_g_Pcd : Point.map (W' := E.toAffine) ((g * σ_n : GK L) : GQ).toAlgHom P_cd =
          P_cd + T₁ - U_g := by
        rw [hmul_rel, hact_comp h_g (σ_n * g), hact_comp σ_n g, hg_Pcd, map_add,
          hσ_n_act_tors0 U_g hUg_tors]
        have hσ_Pcd : Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom P_cd = P_cd + T₁ := by
          dsimp [T₁]; abel
        rw [hσ_Pcd, map_add, map_add, hPcd_H_fixed hh_g_mem,
          hH_fix_tors 0 (hH_le_0 n hh_g_mem) T₁ hT₁_tors, map_neg,
          hH_fix_tors 0 (hH_le_0 n hh_g_mem) U_g hUg_tors]
        abel
      have hg_T₁ : Point.map (W' := E.toAffine) (g : GQ).toAlgHom T₁ = T₁ - (2 : ℕ) • U_g := by
        change Point.map (W' := E.toAffine) (g : GQ).toAlgHom
          (Point.map (σ_n : GQ).toAlgHom P_cd - P_cd) = T₁ - (2 : ℕ) • U_g
        rw [map_sub, ← hact_comp g σ_n P_cd, hσn_g_Pcd, hg_Pcd, two_nsmul]
        abel
      have hT₁_split : T₁ = (T₁ - (2 : ℕ) • U_g) + (2 : ℕ) • U_g := by abel
      have hm_T₁ : m_half • T₁ =
          m_half • (T₁ - (2 : ℕ) • U_g) + (ℓ + 1) • U_g := by
        conv_lhs => rhs; rw [hT₁_split]
        rw [nsmul_add, ← mul_nsmul', mul_comm m_half 2, hm_half_eq]
      have hℓ_Ug : ℓ • U_g = 0 := hUg_tors
      rw [add_nsmul, one_nsmul, hℓ_Ug, zero_add] at hm_T₁
      dsimp [R₀]
      rw [map_add, map_nsmul, hg_Pcd, hg_T₁, hm_T₁]
      abel
    obtain ⟨R_L, hR_L⟩ : ∃ R_L : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point,
        toQbarPointNF L A B R_L = R₀ := by
      cases hR₀ : R₀ with
      | zero => exact ⟨0, map_zero _⟩
      | some x_qb y_qb hns_qb =>
        have hx_fix : ∀ g ∈ GK L, g x_qb = x_qb := by
          intro g hg
          have hpt := hR₀_GK_fixed ⟨g, hg⟩
          rw [hR₀, Point.map_some, Point.some.injEq] at hpt
          exact hpt.1
        have hy_fix : ∀ g ∈ GK L, g y_qb = y_qb := by
          intro g hg
          have hpt := hR₀_GK_fixed ⟨g, hg⟩
          rw [hR₀, Point.map_some, Point.some.injEq] at hpt
          exact hpt.2
        have hx_L : (x_qb : ℂ) ∈ L := (forall_GK_apply_eq_iff L).mp hx_fix
        have hy_L : (y_qb : ℂ) ∈ L := (forall_GK_apply_eq_iff L).mp hy_fix
        let xL : L := ⟨(x_qb : ℂ), hx_L⟩
        let yL : L := ⟨(y_qb : ℂ), hy_L⟩
        have hxL_incl : inclQbar L xL = x_qb := Subtype.ext rfl
        have hyL_incl : inclQbar L yL = y_qb := Subtype.ext rfl
        have hns_bc : (Affine.baseChange E.toAffine L).Nonsingular xL yL :=
          shortBaseChange_nonsingular_of_algHom_injective (inclQbar L)
            hxL_incl hyL_incl hns_qb
        let eqv := affineCurveEqPointEquiv (by
          ext <;> simp [E, Affine.baseChange, shortWeierstrassCurve] :
            Affine.baseChange E.toAffine L =
              (shortWeierstrassCurve (A : L) (B : L)).toAffine)
        refine ⟨eqv (Point.some xL yL hns_bc), ?_⟩
        dsimp [toQbarPointNF]
        change Point.map (inclQbar L) (eqv.symm (eqv (Point.some xL yL hns_bc))) = _
        rw [eqv.symm_apply_apply, Point.map_some]
        congr 1
    have hrel_L :
        ∑ a : Fin R_CM, ((c a).val • B_pts a + (d a).val • φ_L (B_pts a)) = ℓ • R_L := by
      apply toQbarPointNF_injective L A B
      rw [map_nsmul, hR_L, hℓ_R₀]
    obtain ⟨hc0, hd0⟩ := hB_cm_mod c d R_L hrel_L
    rcases hcd_ne0 with hc | hd
    · exact hc hc0
    · exact hd hd0
  have hsurj_all : ∀ n : ℕ,
      ∀ target : Fin R_CM → (Fin 2 → ZMod (ellLvl ℓ n)),
        ∃ h ∈ H_sub n, kumVec n h = target := by
    intro n
    have hstep : ∀ (k : ℕ), k ≤ n →
        ∀ target : Fin R_CM → (Fin 2 → ZMod (ellLvl ℓ k)),
          ∃ h ∈ H_sub n, kumVec k h = target := by
      intro k hk_le
      induction k with
      | zero => exact hsurj_level0 n
      | succ k ih =>
        intro target
        have hk_le' : k ≤ n := Nat.le_of_succ_le hk_le
        let target_lo : Fin R_CM → (Fin 2 → ZMod (ellLvl ℓ k)) :=
          fun i b ↦ (target i b).cast
        obtain ⟨h₀, hh₀_mem, hh₀_eq⟩ := ih hk_le' target_lo
        let diff_hi : Fin R_CM → (Fin 2 → ZMod (ellLvl ℓ (k + 1))) :=
          target - kumVec (k + 1) h₀
        have hdiff_cast0 : ∀ (i : Fin R_CM) (b : Fin 2),
            ((diff_hi i b).cast : ZMod (ellLvl ℓ k)) = 0 := by
          intro i b
          dsimp [diff_hi]
          have hcast_sub : ((target i b - kumVec (k + 1) h₀ i b).cast : ZMod (ellLvl ℓ k)) =
              (target i b).cast - (kumVec (k + 1) h₀ i b).cast := by
            let φ := ZMod.castHom (ellLvl_dvd_succ ℓ k) (ZMod (ellLvl ℓ k))
            exact map_sub φ (target i b) (kumVec (k + 1) h₀ i b)
          rw [hcast_sub, hkumVec_compat k h₀ i b]
          have hlo := congrFun (congrFun hh₀_eq i) b
          dsimp [target_lo] at hlo
          rw [hlo, sub_self]
        have hdiff_dvd : ∀ (i : Fin R_CM) (b : Fin 2), ellLvl ℓ k ∣ (diff_hi i b).val := by
          intro i b
          have hc0 := hdiff_cast0 i b
          rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hc0
          exact hc0
        let u : Fin R_CM → (Fin 2 → ZMod ℓ) :=
          fun i b ↦ (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ZMod ℓ)
        obtain ⟨h₁, hh₁_mem, hh₁_eq⟩ := hsurj_level0 n u
        have hh₀_k1 : h₀ ∈ H_sub (k + 1) := hH_desc hk_le hh₀_mem
        have hh₁_k1 : h₁ ∈ H_sub (k + 1) := hH_desc hk_le hh₁_mem
        refine ⟨h₀ * h₁ ^ (ellLvl ℓ k),
          (H_sub n).mul_mem hh₀_mem ((H_sub n).pow_mem hh₁_mem _), ?_⟩
        rw [hkumVec_H_add (k + 1) _ hh₀_k1, hkumVec_H_pow (k + 1) hh₁_k1]
        have hcast_0 : ∀ (i : Fin R_CM) (b : Fin 2),
            ((kumVec (k + 1) h₁ i b).cast : ZMod ℓ) = u i b := by
          have hdesc_kum : ∀ (m : ℕ) (i : Fin R_CM) (b : Fin 2),
              ((kumVec m h₁ i b).cast : ZMod ℓ) = kumVec 0 h₁ i b := by
            intro m
            induction m with
            | zero => intro i b; exact ZMod.cast_id ℓ (kumVec 0 h₁ i b)
            | succ m ihm =>
              intro i b
              have hcomp : ((kumVec (m + 1) h₁ i b).cast : ZMod ℓ) =
                  (((kumVec (m + 1) h₁ i b).cast : ZMod (ellLvl ℓ m)).cast : ZMod ℓ) := by
                simp only [ZMod.cast_eq_val, ZMod.val_natCast]
                conv_lhs => rw [← Nat.div_add_mod (kumVec (m + 1) h₁ i b).val (ellLvl ℓ m)]
                push_cast
                have hm0 : ((ellLvl ℓ m : ℕ) : ZMod ℓ) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr (ellLvl_dvd_zero ℓ m)
                rw [hm0, zero_mul, zero_add]
              rw [hcomp, hkumVec_compat m h₁ i b, ihm i b]
          intro i b
          rw [hdesc_kum (k + 1) i b, hh₁_eq]
        have hpow_eq : (ellLvl ℓ k) • kumVec (k + 1) h₁ = diff_hi := by
          ext i b
          simp only [Pi.smul_apply, nsmul_eq_mul]
          have hc_eq := hcast_0 i b
          dsimp [u] at hc_eq
          rw [ZMod.cast_eq_val] at hc_eq
          have hdvd_ell : (ℓ : ℤ) ∣
              (((kumVec (k + 1) h₁ i b).val : ℤ) -
                (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
            refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp ?_
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
            exact sub_eq_zero.mpr hc_eq
          obtain ⟨q_z, hq_z⟩ := hdvd_ell
          have hmul_z : ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
              ((diff_hi i b).val : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
            have hdiv_z : ((ellLvl ℓ k : ℕ) : ℤ) *
                (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ) = ((diff_hi i b).val : ℤ) := by
              exact_mod_cast Nat.mul_div_cancel' (hdiff_dvd i b)
            have hpow_z : ((ellLvl ℓ k : ℕ) : ℤ) * (ℓ : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) := by
              exact_mod_cast (ellLvl_succ ℓ k).symm
            calc ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
                  ((diff_hi i b).val : ℤ)
                = ((ellLvl ℓ k : ℕ) : ℤ) *
                    (((kumVec (k + 1) h₁ i b).val : ℤ) -
                      (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
                    rw [mul_sub, hdiv_z]
              _ = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
                    rw [hq_z, ← mul_assoc, hpow_z]
          have hzero_zmod : (((ellLvl ℓ k : ℕ) : ZMod (ellLvl ℓ (k + 1))) *
              kumVec (k + 1) h₁ i b) - diff_hi i b = 0 := by
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (ellLvl ℓ (k + 1))).mpr ⟨q_z, hmul_z⟩
            push_cast at hz
            simpa only [ZMod.natCast_zmod_val] using hz
          exact sub_eq_zero.mp hzero_zmod
        rw [hpow_eq]; dsimp [diff_hi]; abel
    exact hstep n le_rfl
  intro n target
  obtain ⟨h, hh_H, hh_kum⟩ := hsurj_all n target
  exact ⟨h, hH_fix_tors n hh_H, fun i ↦ by rw [hkumVec_spec n h i, hh_kum]⟩


set_option maxHeartbeats 1600000 in
/-- **Joint Cartan-Field Bashmakov–Sah Heisenberg Isolation and CM Torsion Tower Over `GK L`**:
For *any* Galois number field `L : IntermediateField ℚ ℂ` containing `I` and `ω₃`, *any* short
integral CM model `shortWeierstrassCurve (A : ℚ) (B : ℚ)` (`A = 0` for `j = 0`, `B = 0` for
`j = 1728`), and *any* `F_CM`-independent tuple `B_pts : Fin R_CM → E_L.toAffine.Point` (`0 < R_CM`,
meaning `cmDouble φ_L B_pts` is `ℤ`-linearly independent), selects an unramified supersingular
congruence prime `ℓ ≥ 7` and constructs analytic torsion bases `Ψ_an n`, levelwise CM matrices
`J_mat n` (`trace = cmTrace isJ0`, `det = 1`), and Bashmakov–Sah Heisenberg commutators
`τ₁, τ₀, γ_heis ∈ GK L` isolating index `0 : Fin R_CM`. -/
theorem exists_cm_bashmakov_sah_heisenberg_elements_nf
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (hI_L : I ∈ L) {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0)
    (isJ0 : Bool) {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hAB : cmShortCond isJ0 A B)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {R_CM : ℕ} (hR : 0 < R_CM)
    {B_pts : Fin R_CM → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hB_double : LinearIndependent ℤ
      (cmDouble (cmEndoEquiv isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃)) B_pts))
    (D : ∀ a : Fin R_CM, AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ (B_pts a)) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : NeZero ℓ),
      7 ≤ ℓ ∧
      ∃ (Ψ_an : ∀ n : ℕ,
          (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
            torsionAddSubgroup
              (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
              (ellLvl ℓ n))
        (J_mat : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n))),
        (∀ n : ℕ, (Ψ_an n).toAddMonoidHom = (D ⟨0, hR⟩).torsionHom (ellLvl ℓ n)) ∧
        (∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)),
          (Ψ_an n ((J_mat n).mulVec v)).1 =
            cmQbarEndo isJ0 hI_L hω₃ hAB (Ψ_an n v).1) ∧
        (∀ n : ℕ,
          (J_mat n).trace = (cmTrace isJ0 : ZMod (ellLvl ℓ n)) ∧ (J_mat n).det = 1) ∧
        ∃ (g₁ g₀ σ₁ τ₁ τ₀ γ_heis : GK L),
          τ₁ = g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹ ∧
          τ₀ = g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹ ∧
          γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹ ∧
          (∀ n : ℕ,
            galoisTorsionRep (Ψ_an n) (τ₁ : GQ) = 1 ∧
              galoisTorsionRep (Ψ_an n) (τ₀ : GQ) = 1) ∧
          (∀ (n : ℕ) (a : Fin R_CM), a.1 ≠ 0 →
            Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
                (τ₁ : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
              (D a).divPt (ellLvl ℓ n) ∧
            Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
                (τ₀ : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
              (D a).divPt (ellLvl ℓ n)) ∧
          (Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (τ₁ : GQ).toAlgHom ((D ⟨0, hR⟩).divPt ℓ) =
            (D ⟨0, hR⟩).divPt ℓ + (Ψ_an 0 ![(2 : ZMod ℓ), 0]).1 ∧
           Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (τ₀ : GQ).toAlgHom ((D ⟨0, hR⟩).divPt ℓ) =
            (D ⟨0, hR⟩).divPt ℓ + (Ψ_an 0 ![0, (2 : ZMod ℓ)]).1) := by
  classical
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let a₀ : Fin R_CM := ⟨0, hR⟩
  let D₀ := D a₀
  let φ_L := cmEndoEquiv isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃)
  let φ_qb := cmQbarEndo isJ0 hI_L hω₃ hAB
  let B_flat : Fin (R_CM + R_CM) → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point :=
    cmDouble φ_L B_pts ∘ finSumFinEquiv.symm
  have hB_flat : LinearIndependent ℤ B_flat :=
    hB_double.comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  obtain ⟨L_mw, hL_mw⟩ := exists_prime_cutoff_mod_ell_indep_nf hB_flat
  obtain ⟨ℓ, hℓ_gt, hℓ, hℓ_congr⟩ :=
    exists_prime_gt_cm_congr isJ0 (max (max 7 L_mw) (discr L).natAbs)
  have hℓ7 : 7 ≤ ℓ :=
    ((le_max_left 7 L_mw).trans (le_max_left _ _)).trans hℓ_gt.le
  have hℓ_mw : L_mw ≤ ℓ :=
    ((le_max_right 7 L_mw).trans (le_max_left _ _)).trans hℓ_gt.le
  have hℓ_discr_gt : (discr L).natAbs < ℓ :=
    (le_max_right (max 7 L_mw) (discr L).natAbs).trans_lt hℓ_gt
  have hℓ_odd : 2 < ℓ := by omega
  have hℓ_fact : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_ne : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hnot_dvd_discr : ¬ (ℓ : ℤ) ∣ discr L := by
    intro hdvd
    have hdvd_nat : ℓ ∣ (discr L).natAbs := Int.natCast_dvd.mp hdvd
    have hle : ℓ ≤ (discr L).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero L)) hdvd_nat
    omega
  obtain ⟨ι_ℓ⟩ := (inferInstance : Nonempty (qbar →+* Qpbar ℓ))
  have hinertia_le : inertia ℓ ≤ localGal L ι_ℓ :=
    (not_dvd_discr_iff ℓ L).mp hnot_dvd_discr ι_ℓ
  have hB_cm_mod : ∀ (c d : Fin R_CM → ZMod ℓ)
      (R_L : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point),
      ∑ a : Fin R_CM, ((c a).val • B_pts a + (d a).val • φ_L (B_pts a)) = ℓ • R_L →
        c = 0 ∧ d = 0 := by
    intro c d R_L hrel
    let u_flat : Fin (R_CM + R_CM) → ZMod ℓ := Sum.elim c d ∘ finSumFinEquiv.symm
    have hflat_rel : ∑ k : Fin (R_CM + R_CM), (u_flat k).val • B_flat k = ℓ • R_L := by
      have hterm : (∑ k : Fin (R_CM + R_CM), (u_flat k).val • B_flat k) =
          ∑ k : Fin (R_CM + R_CM),
            (Sum.elim c d (finSumFinEquiv.symm k)).val •
              cmDouble φ_L B_pts (finSumFinEquiv.symm k) := rfl
      have hcomp_symm := Equiv.sum_comp finSumFinEquiv.symm
        (fun s : Fin R_CM ⊕ Fin R_CM ↦ (Sum.elim c d s).val • cmDouble φ_L B_pts s)
      rw [hterm, hcomp_symm, Fintype.sum_sum_type]
      simpa only [cmDouble, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib] using hrel
    have hu0 := hL_mw ℓ hℓ hℓ_mw u_flat R_L hflat_rel
    refine ⟨?_, ?_⟩
    · ext a
      have h1 := congrFun hu0 (finSumFinEquiv (.inl a))
      change (Sum.elim c d) (finSumFinEquiv.symm (finSumFinEquiv (.inl a))) = 0 at h1
      rwa [Equiv.symm_apply_apply] at h1
    · ext a
      have h1 := congrFun hu0 (finSumFinEquiv (.inr a))
      change (Sum.elim c d) (finSumFinEquiv.symm (finSumFinEquiv (.inr a))) = 0 at h1
      rwa [Equiv.symm_apply_apply] at h1
  obtain ⟨⟨Ψ_ref, _, _⟩, hdet_all⟩ := exists_compatible_torsion_tower_and_det_ellLvl A B ℓ
  -- Construct analytic torsion bases `Ψ_an n` across all levels `n : ℕ`:
  have hbij_1 : Function.Bijective (D₀.torsionHom ℓ) := by
    have hinj_comp : Function.Injective ((Ψ_ref 0).symm.toAddMonoidHom.comp (D₀.torsionHom ℓ)) :=
      (Ψ_ref 0).symm.injective.comp (D₀.torsionHom_injective ℓ)
    have hbij_comp : Function.Bijective ((Ψ_ref 0).symm.toAddMonoidHom.comp (D₀.torsionHom ℓ)) :=
      Finite.injective_iff_bijective.mp hinj_comp
    refine ⟨D₀.torsionHom_injective ℓ, fun P ↦ ?_⟩
    obtain ⟨v, hv⟩ := hbij_comp.2 ((Ψ_ref 0).symm P)
    exact ⟨v, (Ψ_ref 0).symm.injective hv⟩
  have hbij_all : ∀ n : ℕ, Function.Bijective (D₀.torsionHom (ellLvl ℓ n)) := by
    intro n
    induction n with
    | zero => exact hbij_1
    | succ n ih =>
      refine ⟨D₀.torsionHom_injective (ellLvl ℓ (n + 1)), ?_⟩
      rintro ⟨P, hP⟩
      have hℓP_tors : ℓ • P ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar)
          (ellLvl ℓ n) := by
        change (ellLvl ℓ n) • (ℓ • P) = 0
        rw [← mul_nsmul', ← ellLvl_succ]
        exact hP
      obtain ⟨v, hv⟩ := ih.2 ⟨ℓ • P, hℓP_tors⟩
      let w : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun j ↦ ((v j).val : ZMod (ellLvl ℓ (n + 1)))
      have hdvd_n : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
      have hquot_n : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
        Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
      have hℓw : ℓ • (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1 = ℓ • P := by
        have h1 := D₀.div_nsmul_torsionHom hdvd_n w
        rw [hquot_n] at h1
        rw [h1]
        have hcast_w : (fun j : Fin 2 ↦ (w j).cast) = v := by
          ext j; dsimp [w]; rw [ZMod.cast_natCast hdvd_n, ZMod.natCast_zmod_val]
        rw [hcast_w, hv]
      have hdiff_tors : P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1 ∈
          torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ := by
        change ℓ • (P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1) = 0
        have hsub_add : P = (P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1) +
            (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1 := by abel
        have hadd := congrArg (fun X ↦ ℓ • X) hsub_add
        rw [nsmul_add, ← hℓw] at hadd
        exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
      obtain ⟨u, hu⟩ := hbij_1.2 ⟨P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1, hdiff_tors⟩
      have hdvd_1 : ℓ ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_zero ℓ (n + 1)
      let w' : Fin 2 → ZMod (ellLvl ℓ (n + 1)) :=
        fun j ↦ ((ellLvl ℓ (n + 1) / ℓ : ℕ) : ZMod (ellLvl ℓ (n + 1))) *
          ((u j).val : ZMod (ellLvl ℓ (n + 1)))
      refine ⟨w + w', Subtype.ext ?_⟩
      rw [map_add, AddSubgroup.coe_add, D₀.torsionHom_mul_quot hdvd_1 u, hu]
      dsimp; abel
  let Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) :=
    fun n ↦ AddEquiv.ofBijective (D₀.torsionHom (ellLvl ℓ n)) (hbij_all n)
  have hΨ_an_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D₀.torsionHom (ellLvl ℓ n) :=
    fun _ ↦ rfl
  have hΨ_apply : ∀ (m : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ m)),
      Ψ_an m v = D₀.torsionHom (ellLvl ℓ m) v :=
    fun m v ↦ DFunLike.congr_fun (hΨ_an_hom m) v
  have hrep_compat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val := by
    intro σ n
    let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    ext a b
    set col_b := (galoisTorsionRep (Ψ_an (n + 1)) σ).val.mulVec (Pi.single b 1)
    have hpt_hi : Point.map σ.toAlgHom (Ψ_an (n + 1) (Pi.single b 1)).1 =
        (Ψ_an (n + 1) col_b).1 :=
      (galoisTorsionRep_mulVec_iff (Ψ_an (n + 1)) σ (Pi.single b 1) col_b).mp rfl
    have hpt_lo := congrArg (fun P ↦ ℓ • P) hpt_hi
    rw [← map_nsmul] at hpt_lo
    have hlhs : ℓ • (Ψ_an (n + 1) (Pi.single b 1)).1 = (Ψ_an n (Pi.single b 1)).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd (Pi.single b (1 : ZMod (ellLvl ℓ (n + 1))))
      rw [hquot] at h1
      refine h1.trans (congrArg Subtype.val (congrArg (D₀.torsionHom (ellLvl ℓ n)) ?_))
      ext j; by_cases hj : j = b <;> simp [hj]
    have hrhs : ℓ • (Ψ_an (n + 1) col_b).1 = (Ψ_an n (fun j ↦ φ (col_b j))).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd col_b
      rwa [hquot] at h1
    rw [hlhs, hrhs] at hpt_lo
    have hmv_lo := (galoisTorsionRep_mulVec_iff (Ψ_an n) σ (Pi.single b 1)
      (fun j ↦ φ (col_b j))).mpr hpt_lo
    have ha := congrFun hmv_lo a
    rw [Matrix.mulVec_single_one] at ha
    have hcol_a : col_b a = (galoisTorsionRep (Ψ_an (n + 1)) σ).val a b := by
      dsimp [col_b]; rw [Matrix.mulVec_single_one]; rfl
    change φ ((galoisTorsionRep (Ψ_an (n + 1)) σ).val a b) =
      (galoisTorsionRep (Ψ_an n) σ).val a b
    rw [← hcol_a]; exact ha.symm
  -- Levelwise CM matrices `J_mat n : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n))`:
  have hφ_tors : ∀ (m : ℕ) {T : (Affine.baseChange E.toAffine qbar).Point},
      T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) m →
      φ_qb T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) m := by
    intro m T hT
    change m • φ_qb T = 0
    rw [← map_nsmul, (hT : m • T = 0), map_zero]
  let φ_vec (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)) : Fin 2 → ZMod (ellLvl ℓ n) :=
    (Ψ_an n).symm ⟨φ_qb (Ψ_an n v).1, hφ_tors (ellLvl ℓ n) (Ψ_an n v).2⟩
  have hφ_vec_spec : ∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)),
      (Ψ_an n (φ_vec n v)).1 = φ_qb (Ψ_an n v).1 := fun n v ↦
    congrArg Subtype.val ((Ψ_an n).apply_symm_apply _)
  have hφ_vec_add : ∀ (n : ℕ) (u v : Fin 2 → ZMod (ellLvl ℓ n)),
      φ_vec n (u + v) = φ_vec n u + φ_vec n v := by
    intro n u v
    apply (Ψ_an n).injective
    apply Subtype.ext
    rw [map_add, AddSubgroup.coe_add, hφ_vec_spec, hφ_vec_spec, hφ_vec_spec,
      map_add, AddSubgroup.coe_add, map_add]
  have hφ_vec_smul : ∀ (n : ℕ) (c : ZMod (ellLvl ℓ n)) (v : Fin 2 → ZMod (ellLvl ℓ n)),
      φ_vec n (c • v) = c • φ_vec n v := by
    intro n c v
    have hnsmul : ∀ (k : ℕ) (w : Fin 2 → ZMod (ellLvl ℓ n)),
        φ_vec n (k • w) = k • φ_vec n w := by
      intro k w
      induction k with
      | zero =>
        apply (Ψ_an n).injective; apply Subtype.ext
        rw [zero_nsmul, zero_nsmul, hφ_vec_spec, map_zero, AddSubgroup.coe_zero, map_zero]
      | succ k ih => rw [succ_nsmul, succ_nsmul, hφ_vec_add, ih]
    have hc_eq : ∀ w : Fin 2 → ZMod (ellLvl ℓ n), c • w = c.val • w := by
      intro w; ext b; simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    rw [hc_eq v, hc_eq (φ_vec n v), hnsmul]
  let J_mat (n : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n)) :=
    Matrix.of fun a b ↦ φ_vec n (Pi.single b 1) a
  have hJ_mulVec : ∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)),
      (J_mat n).mulVec v = φ_vec n v := by
    intro n v
    have hv_eq : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      ext b; fin_cases b <;> simp
    conv_lhs => rw [hv_eq]
    conv_rhs => rw [hv_eq]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one, hφ_vec_add, hφ_vec_smul, hφ_vec_smul]
    rfl
  have hJ_spec : ∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)),
      (Ψ_an n ((J_mat n).mulVec v)).1 = φ_qb (Ψ_an n v).1 := by
    intro n v; rw [hJ_mulVec, hφ_vec_spec]
  have hJ_quad : ∀ n : ℕ,
      J_mat n * J_mat n = (cmTrace isJ0 : ZMod (ellLvl ℓ n)) • J_mat n - 1 := by
    intro n
    ext a b
    have hmv : ((J_mat n * J_mat n).mulVec (Pi.single b 1)) =
        (((cmTrace isJ0 : ZMod (ellLvl ℓ n)) • J_mat n - 1).mulVec (Pi.single b 1)) := by
      apply (Ψ_an n).injective
      apply Subtype.ext
      rw [← Matrix.mulVec_mulVec, hJ_spec, hJ_spec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, map_sub, AddSubgroup.coe_sub]
      have hz_smul : ∀ w : Fin 2 → ZMod (ellLvl ℓ n),
          (Ψ_an n ((cmTrace isJ0 : ZMod (ellLvl ℓ n)) • w)).1 = cmTrace isJ0 • (Ψ_an n w).1 := by
        intro w
        cases isJ0
        · dsimp [cmTrace]; simp [map_zero]
        · dsimp [cmTrace]; simp [map_neg]
      rw [hz_smul, hJ_spec]
      have hq := cmQbarEndo_quad isJ0 hI_L hω₃ hAB (Ψ_an n (Pi.single b 1)).1
      dsimp at hq
      apply eq_sub_of_add_eq
      have hq' : (φ_qb (φ_qb (Ψ_an n (Pi.single b 1)).1) + (Ψ_an n (Pi.single b 1)).1) -
          cmTrace isJ0 • φ_qb (Ψ_an n (Pi.single b 1)).1 =
          φ_qb (φ_qb (Ψ_an n (Pi.single b 1)).1) -
            cmTrace isJ0 • φ_qb (Ψ_an n (Pi.single b 1)).1 + (Ψ_an n (Pi.single b 1)).1 := by
        abel
      exact sub_eq_zero.mp (hq'.trans hq)
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hmv
    exact congrFun hmv a
  have hJ_compat : ∀ n : ℕ,
      (J_mat (n + 1)).map (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) = J_mat n := by
    intro n
    let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    ext a b
    set col_b := (J_mat (n + 1)).mulVec (Pi.single b 1)
    have hpt_hi : (Ψ_an (n + 1) col_b).1 = φ_qb (Ψ_an (n + 1) (Pi.single b 1)).1 :=
      hJ_spec (n + 1) (Pi.single b 1)
    have hpt_lo := congrArg (fun P ↦ ℓ • P) hpt_hi
    rw [← map_nsmul φ_qb] at hpt_lo
    have hlhs : ℓ • (Ψ_an (n + 1) col_b).1 = (Ψ_an n (fun j ↦ φ (col_b j))).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd col_b
      rwa [hquot] at h1
    have hrhs : ℓ • (Ψ_an (n + 1) (Pi.single b 1)).1 = (Ψ_an n (Pi.single b 1)).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd (Pi.single b (1 : ZMod (ellLvl ℓ (n + 1))))
      rw [hquot] at h1
      refine h1.trans (congrArg Subtype.val (congrArg (D₀.torsionHom (ellLvl ℓ n)) ?_))
      ext j; by_cases hj : j = b <;> simp [hj]
    rw [hlhs, hrhs, ← hJ_spec n (Pi.single b 1)] at hpt_lo
    have hvec := (Ψ_an n).injective (Subtype.ext hpt_lo)
    have ha := congrFun hvec a
    rw [Matrix.mulVec_single_one] at ha
    have hcol_a : col_b a = J_mat (n + 1) a b := by
      dsimp [col_b]; rw [Matrix.mulVec_single_one]; rfl
    change φ (J_mat (n + 1) a b) = J_mat n a b
    rw [← hcol_a]; exact ha
  have hJ_comm : ∀ (n : ℕ) (g : GK L),
      (galoisTorsionRep (Ψ_an n) (g : GQ)).val * J_mat n =
        J_mat n * (galoisTorsionRep (Ψ_an n) (g : GQ)).val := by
    intro n g
    ext a b
    have hmv : ((galoisTorsionRep (Ψ_an n) (g : GQ)).val * J_mat n).mulVec (Pi.single b 1) =
        (J_mat n * (galoisTorsionRep (Ψ_an n) (g : GQ)).val).mulVec (Pi.single b 1) := by
      apply (Ψ_an n).injective
      apply Subtype.ext
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJ_spec]
      have h1 : (Ψ_an n ((galoisTorsionRep (Ψ_an n) (g : GQ)).val.mulVec
          ((J_mat n).mulVec (Pi.single b 1)))).1 =
          Point.map (g : GQ).toAlgHom (Ψ_an n ((J_mat n).mulVec (Pi.single b 1))).1 :=
        ((galoisTorsionRep_mulVec_iff (Ψ_an n) (g : GQ) _ _).mp rfl).symm
      have h2 : (Ψ_an n ((galoisTorsionRep (Ψ_an n) (g : GQ)).val.mulVec (Pi.single b 1))).1 =
          Point.map (g : GQ).toAlgHom (Ψ_an n (Pi.single b 1)).1 :=
        ((galoisTorsionRep_mulVec_iff (Ψ_an n) (g : GQ) _ _).mp rfl).symm
      rw [h1, hJ_spec, h2, point_map_cmQbarEndo isJ0 hI_L hω₃ hAB g]
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hmv
    exact congrFun hmv a
  have hJ0_10_ne : J_mat 0 1 0 ≠ 0 :=
    cmMat_zmod_entry10_ne_zero isJ0 hℓ7 hℓ_congr (hJ_quad 0)
  have hJ_tr_det : ∀ n : ℕ,
      (J_mat n).trace = (cmTrace isJ0 : ZMod (ellLvl ℓ n)) ∧ (J_mat n).det = 1 := by
    intro n
    have hcast_0 : ((J_mat n 1 0).cast : ZMod ℓ) = J_mat 0 1 0 := by
      induction n with
      | zero => exact ZMod.cast_id ℓ (J_mat 0 1 0)
      | succ m ihm =>
        have hcomp : ((J_mat (m + 1) 1 0).cast : ZMod ℓ) =
            (((J_mat (m + 1) 1 0).cast : ZMod (ellLvl ℓ m)).cast : ZMod ℓ) := by
          simp only [ZMod.cast_eq_val, ZMod.val_natCast]
          conv_lhs => rw [← Nat.div_add_mod (J_mat (m + 1) 1 0).val (ellLvl ℓ m)]
          push_cast
          have hm0 : ((ellLvl ℓ m : ℕ) : ZMod ℓ) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr (ellLvl_dvd_zero ℓ m)
          rw [hm0, zero_mul, zero_add]
        have hstep : ((J_mat (m + 1) 1 0).cast : ZMod (ellLvl ℓ m)) = J_mat m 1 0 :=
          congrFun (congrFun (hJ_compat m) 1) 0
        rw [hcomp, hstep, ihm]
    have hnot_dvd : ¬ (ℓ ∣ (J_mat n 1 0).val) := by
      intro hdvd
      apply hJ0_10_ne
      rw [← hcast_0, ZMod.cast_eq_val]
      exact (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd
    have hcop_ell : Nat.Coprime (J_mat n 1 0).val ℓ :=
      (hℓ.coprime_iff_not_dvd.mpr hnot_dvd).symm
    have hcop_lvl : ∀ k : ℕ, Nat.Coprime (J_mat n 1 0).val (ellLvl ℓ k) := by
      intro k
      induction k with
      | zero => exact hcop_ell
      | succ k ih => rw [ellLvl_succ]; exact ih.mul_right hcop_ell
    let u_n : (ZMod (ellLvl ℓ n))ˣ := ZMod.unitOfCoprime (J_mat n 1 0).val (hcop_lvl n)
    have hu_n : (u_n : ZMod (ellLvl ℓ n)) = J_mat n 1 0 := by
      change ((ZMod.unitOfCoprime (J_mat n 1 0).val (hcop_lvl n) : (ZMod (ellLvl ℓ n))ˣ) :
        ZMod (ellLvl ℓ n)) = J_mat n 1 0
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    exact cmMat_trace_and_det_of_unit10 (cmTrace isJ0) (hJ_quad n) u_n hu_n
  -- Construct `σ₁ : GK L` (`ρ₀(σ₁) = -1`) and `σ_ns : GK L` (`ρ₀(σ_ns) = c_ns • 1 + d_ns • J₀`, `d_ns ≠ 0`):
  let u₀ : (ZMod ℓ)ˣ := Units.mk0 (J_mat 0 1 0) hJ0_10_ne
  obtain ⟨g_neg, hg_neg_in, hg_neg_cyc⟩ := modCyc_inertia_prime_surjective ι_ℓ (-1 : (ZMod ℓ)ˣ)
  let τ_neg : GK L := ⟨resQ ι_ℓ g_neg, (mem_localGal (K := L) (ι := ι_ℓ)).mp (hinertia_le hg_neg_in)⟩
  have hdet_neg : (galoisTorsionRep (Ψ_an 0) (τ_neg : GQ)).val.det = (-1 : ZMod ℓ) :=
    (hdet_all 0 (Ψ_an 0) (τ_neg : GQ)).trans (congrArg Units.val hg_neg_cyc)
  have hM_neg_decomp := cmMat_comm_of_unit10 u₀ rfl (hJ_comm 0 τ_neg)
  dsimp only at hM_neg_decomp
  let σ₁ : GK L := τ_neg ^ (ℓ + 1)
  have hσ₁_0 : (galoisTorsionRep (Ψ_an 0) (σ₁ : GQ)).val = -1 := by
    change (galoisTorsionRep (Ψ_an 0) (((τ_neg ^ (ℓ + 1) : GK L) : GQ))).val = -1
    rw [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val]
    have hpow := cmMat_pow_ell_add_one_zmod isJ0 hℓ7 hℓ_congr (hJ_quad 0)
      ((galoisTorsionRep (Ψ_an 0) (τ_neg : GQ)).val 0 0 -
        ((galoisTorsionRep (Ψ_an 0) (τ_neg : GQ)).val 1 0 * (↑u₀⁻¹ : ZMod ℓ)) * J_mat 0 0 0)
      ((galoisTorsionRep (Ψ_an 0) (τ_neg : GQ)).val 1 0 * (↑u₀⁻¹ : ZMod ℓ))
    rw [← hM_neg_decomp] at hpow
    rw [hpow, hdet_neg, neg_one_smul]
  have hσ₁_pow_negI : ∀ n : ℕ,
      (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK L) : GQ)).val = -1 := by
    intro n
    have hpow := neg_one_pow_lift_prime_pow hℓ hℓ_odd
      (fun k ↦ (galoisTorsionRep (Ψ_an k) (σ₁ : GQ)).val)
      hσ₁_0 (hrep_compat (σ₁ : GQ)) n
    rw [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val]
    exact hpow
  obtain ⟨u_ns, hu_ns⟩ := exists_nonsquare_unit_zmod hℓ7
  obtain ⟨g_ns, hg_ns_in, hg_ns_cyc⟩ := modCyc_inertia_prime_surjective ι_ℓ u_ns
  let σ_ns : GK L := ⟨resQ ι_ℓ g_ns, (mem_localGal (K := L) (ι := ι_ℓ)).mp (hinertia_le hg_ns_in)⟩
  have hdet_ns : (galoisTorsionRep (Ψ_an 0) (σ_ns : GQ)).val.det = u_ns.val :=
    (hdet_all 0 (Ψ_an 0) (σ_ns : GQ)).trans (congrArg Units.val hg_ns_cyc)
  let d_ns : ZMod ℓ := (galoisTorsionRep (Ψ_an 0) (σ_ns : GQ)).val 1 0 * (↑u₀⁻¹ : ZMod ℓ)
  let c_ns : ZMod ℓ := (galoisTorsionRep (Ψ_an 0) (σ_ns : GQ)).val 0 0 - d_ns * J_mat 0 0 0
  have hσ_ns_rep : (galoisTorsionRep (Ψ_an 0) (σ_ns : GQ)).val = c_ns • 1 + d_ns • J_mat 0 :=
    cmMat_comm_of_unit10 u₀ rfl (hJ_comm 0 σ_ns)
  have hd_ns_ne0 : d_ns ≠ 0 := by
    intro hd0
    have hdet_eq : (galoisTorsionRep (Ψ_an 0) (σ_ns : GQ)).val.det = c_ns ^ 2 := by
      rw [hσ_ns_rep, hd0, zero_smul, add_zero, Matrix.det_smul, Fintype.card_fin,
        Matrix.det_one, mul_one]
    exact hu_ns c_ns (hdet_eq.symm.trans hdet_ns)
  -- Invoke Cartan-field Bashmakov–Sah across all levels `n : ℕ`:
  have hsurj := bashmakov_sah_cm_target_exists_nf hI_L hω₃ isJ0 hAB hω₁ τ hA_τ hB_τ hR D
    hℓ hℓ7 hℓ_congr hB_cm_mod Ψ_an hΨ_an_hom (J_mat 0) (hJ_spec 0) (hJ_quad 0)
    σ_ns c_ns d_ns hd_ns_ne0 hσ_ns_rep hrep_compat σ₁ hσ₁_pow_negI
  let mkTargetSet (b_nat : Fin 2 → ℕ) (n : ℕ) : Set (GK L) :=
    (⋂ v : Fin 2 → ZMod (ellLvl ℓ n),
      {g : GK L |
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom (Ψ_an n v).1 = (Ψ_an n v).1}) ∩
    (⋂ a : Fin R_CM,
      {g : GK L |
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
          (D a).divPt (ellLvl ℓ n) +
            (Ψ_an n (if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ n)) else 0)).1})
  have hClosed_target : ∀ (b_nat : Fin 2 → ℕ) (n : ℕ), IsClosed (mkTargetSet b_nat n) := by
    intro b_nat n
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun v ↦ isClosed_galPoint_eq_nf L _ _
    · exact isClosed_iInter fun a ↦ isClosed_galPoint_eq_nf L _ _
  have hNonempty_target : ∀ (b_nat : Fin 2 → ℕ) (n : ℕ), (mkTargetSet b_nat n).Nonempty := by
    intro b_nat n
    let t_n : Fin R_CM → (Fin 2 → ZMod (ellLvl ℓ n)) :=
      fun a ↦ if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ n)) else 0
    obtain ⟨h, hh_tors, hh_div⟩ := hsurj n t_n
    exact ⟨h, Set.mem_inter
      (Set.mem_iInter.mpr fun v ↦ hh_tors (Ψ_an n v).1 (Ψ_an n v).2)
      (Set.mem_iInter.mpr fun a ↦ hh_div a)⟩
  have hStep_target : ∀ (b_nat : Fin 2 → ℕ) (n : ℕ),
      mkTargetSet b_nat (n + 1) ⊆ mkTargetSet b_nat n := by
    intro b_nat n g ⟨hg_tors, hg_div⟩
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    refine Set.mem_inter ?_ ?_
    · refine Set.mem_iInter.mpr fun v ↦ ?_
      let w : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun b ↦ ((v b).val : ZMod (ellLvl ℓ (n + 1)))
      have hw : Point.map (W' := E.toAffine) (g : GQ).toAlgHom (Ψ_an (n + 1) w).1 =
          (Ψ_an (n + 1) w).1 := Set.mem_iInter.mp hg_tors w
      have hℓw := congrArg (fun P ↦ ℓ • P) hw
      have h1 := D₀.div_nsmul_torsionHom hdvd w
      rw [hquot] at h1
      have hcast_w : (fun b : Fin 2 ↦ (w b).cast) = v := by
        ext b; dsimp [w]; rw [ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]
      rw [hcast_w, ← hΨ_apply (n + 1), ← hΨ_apply n] at h1
      change Point.map (g : GQ).toAlgHom (Ψ_an n v).1 = (Ψ_an n v).1
      rw [← h1, map_nsmul]
      exact hℓw
    · refine Set.mem_iInter.mpr fun a ↦ ?_
      have hi : Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D a).divPt (ellLvl ℓ (n + 1))) =
          (D a).divPt (ellLvl ℓ (n + 1)) +
            (Ψ_an (n + 1) (if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ (n + 1))) else 0)).1 :=
        Set.mem_iInter.mp hg_div a
      have hℓi := congrArg (fun P ↦ ℓ • P) hi
      have hdiv_lo : ℓ • (D a).divPt (ellLvl ℓ (n + 1)) = (D a).divPt (ellLvl ℓ n) := by
        have h1 := (D a).div_nsmul_divPt hdvd
        rwa [hquot] at h1
      let t_hi : Fin 2 → ZMod (ellLvl ℓ (n + 1)) :=
        if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ (n + 1))) else 0
      let t_lo : Fin 2 → ZMod (ellLvl ℓ n) :=
        if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ n)) else 0
      have htors_lo : ℓ • (Ψ_an (n + 1) t_hi).1 = (Ψ_an n t_lo).1 := by
        have h1 := D₀.div_nsmul_torsionHom hdvd t_hi
        rw [hquot, ← hΨ_apply (n + 1), ← hΨ_apply n] at h1
        have hcast_t : (fun b : Fin 2 ↦ (t_hi b).cast) = t_lo := by
          ext b; dsimp [t_hi, t_lo]
          split_ifs
          · rw [ZMod.cast_natCast hdvd]
          · simp
        rwa [hcast_t] at h1
      change Point.map (g : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
        (D a).divPt (ellLvl ℓ n) + (Ψ_an n t_lo).1
      rw [← hdiv_lo, map_nsmul, hℓi, nsmul_add, hdiv_lo, htors_lo]
  obtain ⟨g₁, hg₁⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (mkTargetSet ![1, 0]) (hStep_target ![1, 0]) (hNonempty_target ![1, 0])
    (hClosed_target ![1, 0] 0).isCompact (hClosed_target ![1, 0])
  obtain ⟨g₀, hg₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (mkTargetSet ![0, 1]) (hStep_target ![0, 1]) (hNonempty_target ![0, 1])
    (hClosed_target ![0, 1] 0).isCompact (hClosed_target ![0, 1])
  let τ₁ : GK L := g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹
  let τ₀ : GK L := g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹
  let γ_heis : GK L := τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹
  have hcomm_props : ∀ (b_nat : Fin 2 → ℕ) (g_b : GK L),
      g_b ∈ ⋂ n : ℕ, mkTargetSet b_nat n →
      let τ_b : GK L := g_b * σ₁ * g_b⁻¹ * σ₁⁻¹
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_b : GQ) = 1) ∧
      (∀ (n : ℕ) (a : Fin R_CM), a.1 ≠ 0 →
        Point.map (W' := E.toAffine) (τ_b : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
          (D a).divPt (ellLvl ℓ n)) ∧
      (Point.map (W' := E.toAffine) (τ_b : GQ).toAlgHom (D₀.divPt ℓ) =
        D₀.divPt ℓ + (Ψ_an 0 (fun b ↦ (2 * (b_nat b : ZMod ℓ)))).1) := by
    intro b_nat g_b hg_b τ_b
    have hgb_tors : ∀ (n : ℕ) (T : (Affine.baseChange E.toAffine qbar).Point),
        T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
        Point.map (W' := E.toAffine) (g_b : GQ).toAlgHom T = T := by
      intro n T hT
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      rw [← hv1]
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hg_b n).1 v
    have hgb_rep1 : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (g_b : GQ) = 1 := by
      intro n
      apply Units.ext
      ext a c
      have hmv := (galoisTorsionRep_mulVec_iff (Ψ_an n) (g_b : GQ) (Pi.single c 1)
        (Pi.single c 1)).mpr (hgb_tors n _ (Ψ_an n (Pi.single c 1)).2)
      simpa [Matrix.mulVec_single_one, Pi.single_apply, Matrix.one_apply] using congrFun hmv a
    have hgb_inv_tors : ∀ (n : ℕ) (T : (Affine.baseChange E.toAffine qbar).Point),
        T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
        Point.map (W' := E.toAffine) ((g_b⁻¹ : GK L) : GQ).toAlgHom T = T := by
      intro n T hT
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      rw [← hv1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an n) ((g_b⁻¹ : GK L) : GQ) v v).mp
      rw [Subgroup.coe_inv, map_inv, hgb_rep1 n, inv_one, Units.val_one, Matrix.one_mulVec]
    have hτ_rep1 : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_b : GQ) = 1 := by
      intro n
      change galoisTorsionRep (Ψ_an n) (((g_b * σ₁ * g_b⁻¹ * σ₁⁻¹ : GK L) : GQ)) = 1
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        Subgroup.coe_inv, map_mul, map_mul, map_mul, map_inv, map_inv, hgb_rep1 n,
        one_mul, inv_one, mul_one, mul_inv_cancel]
    have hact_comp : ∀ (u v : GK L) (P : (Affine.baseChange E.toAffine qbar).Point),
        Point.map (W' := E.toAffine) ((u * v : GK L) : GQ).toAlgHom P =
          Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom P) := by
      intro u v P
      cases P with
      | zero =>
        change Point.map ((u * v : GK L) : GQ).toAlgHom 0 =
          Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom 0)
        rw [Point.map_zero, Point.map_zero, Point.map_zero]
      | some x y hns => rw [Point.map_some, Point.map_some, Point.map_some]; rfl
    have hact_inv : ∀ (u : GK L) (P Q : (Affine.baseChange E.toAffine qbar).Point),
        Point.map (W' := E.toAffine) (u : GQ).toAlgHom P = Q →
        Point.map (W' := E.toAffine) ((u⁻¹ : GK L) : GQ).toAlgHom Q = P := by
      intro u P Q hPQ
      rw [← hPQ, ← hact_comp u⁻¹ u P, inv_mul_cancel]
      cases P with
      | zero => change Point.map (1 : GQ).toAlgHom 0 = 0; rw [Point.map_zero]
      | some x y hns => rw [Point.map_some]; rfl
    refine ⟨hτ_rep1, ?_, ?_⟩
    · intro n a ha_ne0
      have hgb_a : ∀ (x : GK L),
          (x = g_b ∨ x = g_b⁻¹) →
          ∀ P : (Affine.baseChange E.toAffine qbar).Point,
            P - (D a).divPt (ellLvl ℓ n) ∈
              torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
            Point.map (W' := E.toAffine) (x : GQ).toAlgHom P = P := by
        intro x hx P hP_diff
        have hgb_div : Point.map (W' := E.toAffine) (g_b : GQ).toAlgHom
            ((D a).divPt (ellLvl ℓ n)) = (D a).divPt (ellLvl ℓ n) := by
          have h := Set.mem_iInter.mp (Set.mem_iInter.mp hg_b n).2 a
          simp [ha_ne0] at h; exact h
        have hgb_inv_div : Point.map (W' := E.toAffine) ((g_b⁻¹ : GK L) : GQ).toAlgHom
            ((D a).divPt (ellLvl ℓ n)) = (D a).divPt (ellLvl ℓ n) :=
          hact_inv g_b _ _ hgb_div
        set T := P - (D a).divPt (ellLvl ℓ n)
        have hP_eq : P = (D a).divPt (ellLvl ℓ n) + T := by dsimp [T]; abel
        rw [hP_eq, map_add]
        rcases hx with rfl | rfl
        · rw [hgb_div, hgb_tors n T hP_diff]
        · rw [hgb_inv_div, hgb_inv_tors n T hP_diff]
      have hσinv_diff :
          Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK L) : GQ).toAlgHom
              ((D a).divPt (ellLvl ℓ n)) -
            (D a).divPt (ellLvl ℓ n) ∈
          torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
        change (ellLvl ℓ n) • _ = 0
        have h1 : (ellLvl ℓ n) • Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom
            ((D a).divPt (ellLvl ℓ n)) = (ellLvl ℓ n) • (D a).divPt (ellLvl ℓ n) := by
          rw [← map_nsmul, (D a).nsmul_divPt, point_map_toQbarPointNF L A B σ₁⁻¹ (B_pts a)]
        have hsp : Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
            (Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) -
              (D a).divPt (ellLvl ℓ n)) + (D a).divPt (ellLvl ℓ n) := by abel
        have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsp
        rw [nsmul_add, h1] at h2
        exact add_right_cancel (h2.symm.trans (zero_add _).symm)
      change Point.map (W' := E.toAffine) ((g_b * σ₁ * g_b⁻¹ * σ₁⁻¹ : GK L) : GQ).toAlgHom
        ((D a).divPt (ellLvl ℓ n)) = (D a).divPt (ellLvl ℓ n)
      rw [hact_comp (g_b * σ₁ * g_b⁻¹) σ₁⁻¹, hact_comp (g_b * σ₁) g_b⁻¹, hact_comp g_b σ₁]
      rw [hgb_a g_b⁻¹ (Or.inr rfl) _ hσinv_diff]
      have hσ1_cancel : Point.map (W' := E.toAffine) (σ₁ : GQ).toAlgHom
          (Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n))) =
          (D a).divPt (ellLvl ℓ n) := by
        rw [← hact_comp σ₁ σ₁⁻¹, mul_inv_cancel]
        cases (D a).divPt (ellLvl ℓ n) with
        | zero => change Point.map (1 : GQ).toAlgHom 0 = 0; rw [Point.map_zero]
        | some x y hns => rw [Point.map_some]; rfl
      rw [hσ1_cancel]
      exact hgb_a g_b (Or.inl rfl) _ (by rw [sub_self]; exact zero_mem _)
    · let u_vec : Fin 2 → ZMod ℓ := fun b ↦ (b_nat b : ZMod ℓ)
      have hgb_0 : Point.map (W' := E.toAffine) (g_b : GQ).toAlgHom (D₀.divPt ℓ) =
          D₀.divPt ℓ + (Ψ_an 0 u_vec).1 := by
        have h := Set.mem_iInter.mp (Set.mem_iInter.mp hg_b 0).2 a₀
        simpa [a₀, D₀, u_vec] using h
      have hgb_inv_0 : Point.map (W' := E.toAffine) ((g_b⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) =
          D₀.divPt ℓ - (Ψ_an 0 u_vec).1 := by
        have h1 := hact_inv g_b (D₀.divPt ℓ) (D₀.divPt ℓ + (Ψ_an 0 u_vec).1) hgb_0
        rw [map_add, hgb_inv_tors 0 _ (Ψ_an 0 u_vec).2] at h1
        exact eq_sub_of_add_eq h1
      have hσ1_act_tors0 : ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ,
          Point.map (W' := E.toAffine) (σ₁ : GQ).toAlgHom T = -T := by
        intro T hT
        obtain ⟨v, hv⟩ := (Ψ_an 0).surjective ⟨T, hT⟩
        have hv1 : (Ψ_an 0 v).1 = T := congrArg Subtype.val hv
        have hneg1 : (Ψ_an 0 (-v)).1 = -(Ψ_an 0 v).1 := by rw [map_neg, AddSubgroup.coe_neg]
        rw [← hv1, ← hneg1]
        apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) (σ₁ : GQ) v (-v)).mp
        rw [hσ₁_0]; ext b; fin_cases b <;> simp
      set W_σ := Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) -
        D₀.divPt ℓ
      have hW_tors : W_σ ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ := by
        change ℓ • W_σ = 0
        have h1 : ℓ • Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) = ℓ • D₀.divPt ℓ := by
          have hn := D₀.nsmul_divPt ℓ
          rw [← map_nsmul, hn, point_map_toQbarPointNF L A B σ₁⁻¹ (B_pts a₀)]
        have hsp : Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) =
            W_σ + D₀.divPt ℓ := by dsimp [W_σ]; abel
        have h2 := congrArg (fun X ↦ ℓ • X) hsp
        rw [nsmul_add, h1] at h2
        exact add_right_cancel (h2.symm.trans (zero_add _).symm)
      have hσinv_eq : Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) =
          D₀.divPt ℓ + W_σ := by dsimp [W_σ]; abel
      have hσ1_W : Point.map (W' := E.toAffine) (σ₁ : GQ).toAlgHom (D₀.divPt ℓ + W_σ) =
          D₀.divPt ℓ := by
        rw [← hσinv_eq, ← hact_comp σ₁ σ₁⁻¹, mul_inv_cancel]
        cases D₀.divPt ℓ with
        | zero => change Point.map (1 : GQ).toAlgHom 0 = 0; rw [Point.map_zero]
        | some x y hns => rw [Point.map_some]; rfl
      change Point.map (W' := E.toAffine) ((g_b * σ₁ * g_b⁻¹ * σ₁⁻¹ : GK L) : GQ).toAlgHom
        (D₀.divPt ℓ) = D₀.divPt ℓ + (Ψ_an 0 (fun b ↦ 2 * u_vec b)).1
      rw [hact_comp (g_b * σ₁ * g_b⁻¹) σ₁⁻¹, hact_comp (g_b * σ₁) g_b⁻¹, hact_comp g_b σ₁,
        hσinv_eq, map_add, hgb_inv_0, hgb_inv_tors 0 W_σ hW_tors]
      have hrearr : D₀.divPt ℓ - (Ψ_an 0 u_vec).1 + W_σ =
          (D₀.divPt ℓ + W_σ) - (Ψ_an 0 u_vec).1 := by abel
      rw [hrearr, map_sub, hσ1_W, hσ1_act_tors0 _ (Ψ_an 0 u_vec).2, sub_neg_eq_add,
        map_add, hgb_0, hgb_tors 0 _ (Ψ_an 0 u_vec).2]
      have h2u : (Ψ_an 0 (fun b ↦ 2 * u_vec b)).1 =
          (Ψ_an 0 u_vec).1 + (Ψ_an 0 u_vec).1 := by
        have hfn : (fun b ↦ 2 * u_vec b) = u_vec + u_vec := by ext b; dsimp; ring
        rw [hfn, map_add, AddSubgroup.coe_add]
      rw [h2u]; abel
  obtain ⟨hτ₁_rep, hτ₁_ne0, hτ₁_0⟩ := hcomm_props ![1, 0] g₁ hg₁
  obtain ⟨hτ₀_rep, hτ₀_ne0, hτ₀_0⟩ := hcomm_props ![0, 1] g₀ hg₀
  refine ⟨ℓ, hℓ_fact, hℓ_ne, hℓ7, Ψ_an, J_mat, hΨ_an_hom, hJ_spec, hJ_tr_det,
    g₁, g₀, σ₁, τ₁, τ₀, γ_heis, rfl, rfl, rfl,
    fun n ↦ ⟨hτ₁_rep n, hτ₀_rep n⟩,
    fun n a ha ↦ ⟨hτ₁_ne0 n a ha, hτ₀_ne0 n a ha⟩, ?_, ?_⟩
  · refine hτ₁_0.trans (congrArg (fun X ↦ D₀.divPt ℓ + X) (congrArg Subtype.val
      (congrArg (Ψ_an 0) ?_)))
    ext b; fin_cases b <;> simp
  · refine hτ₀_0.trans (congrArg (fun X ↦ D₀.divPt ℓ + X) (congrArg Subtype.val
      (congrArg (Ψ_an 0) ?_)))
    ext b; fin_cases b <;> simp

end CartanFieldBashmakovSah

end TruthMines.Results.CmNumberFieldBsdRegulator

end
