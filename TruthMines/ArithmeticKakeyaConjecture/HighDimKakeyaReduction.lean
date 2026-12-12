import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.ArithmeticKakeyaConjecture.Defs

/-!
# Non-Weakening Reduction to High-Dimensional Discrete Kakeya Bounds

Formalizes the constructive linear-projection embedding from $\mathbb{Q}^d$ to $\mathbb{Q}$ and
the non-weakening reduction from the 2D Katz–Tao Arithmetic Kakeya Conjecture to full
$(d+1)$-dimensional discrete Kakeya volume bounds:
1. `linear_embedding_injective_on_finset`: any finite subset $S \subset \mathbb{Q}^d$ admits a
   linear functional $\ell(v) = \sum_i v_i q^i$ injective on $S$ (by Vandermonde polynomial
   root avoidance).
2. `high_dim_kakeya_direction_slice_bound`: any finite-slope exponent bound `AdmitsSlopeExponent T α`
   forces a projection bottleneck $|V| \le C \cdot |\{x(v) + t \cdot v : v \in V\}|^\alpha$ in
   arbitrary dimension $d$.
3. `high_dim_kakeya_volume_lower_bound` & `katz_tao_implies_full_discrete_kakeya_dim`:
   assuming `KatzTaoArithmeticKakeyaConjecture`, discrete $(d+1)$-dimensional Kakeya line families
   with $|V| = N^d$ directions across $N$ separated $T$-slices satisfy
   $|E| \ge c \cdot N^{d + 1 - \delta}$ for every $\delta > 0$.
-/

set_option autoImplicit false

namespace TruthMines.ArithmeticKakeyaConjecture

section LinearEmbedding

/-- Linear functional induced by a weight vector $w : \text{Fin } d \to \mathbb{Q}$. -/
def dotWeight {d : ℕ} (w v : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d, v i * w i

theorem dotWeight_add_smul {d : ℕ} (w u v : Fin d → ℚ) (t : ℚ) :
    dotWeight w (fun i => u i + t * v i) = dotWeight w u + t * dotWeight w v := by
  simp only [dotWeight, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private noncomputable def diffPoly {d : ℕ} (x y : Fin d → ℚ) : Polynomial ℚ :=
  ∑ i : Fin d, Polynomial.C (x i - y i) * Polynomial.X ^ (i : ℕ)

private theorem diffPoly_coeff {d : ℕ} (x y : Fin d → ℚ) (i₀ : Fin d) :
    (diffPoly x y).coeff (i₀ : ℕ) = x i₀ - y i₀ := by
  dsimp [diffPoly]
  rw [Polynomial.finsetSum_coeff]
  have hsingle : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      (Polynomial.C (x i - y i) * Polynomial.X ^ (i : ℕ)).coeff (i₀ : ℕ) =
        if i = i₀ then x i₀ - y i₀ else 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : (i₀ : ℕ) = (i : ℕ)
    · have hi : i = i₀ := Fin.ext h.symm
      subst hi
      simp
    · have hi : i ≠ i₀ := fun heq => h (congrArg Fin.val heq).symm
      simp [h, hi]
  rw [Finset.sum_congr rfl hsingle]
  simp

private theorem diffPoly_ne_zero {d : ℕ} {x y : Fin d → ℚ} (hne : x ≠ y) :
    diffPoly x y ≠ 0 := by
  have hcoord : ∃ i₀ : Fin d, x i₀ ≠ y i₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hcoord with ⟨i₀, hi₀⟩
  intro hzero
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff (i₀ : ℕ)) hzero
  rw [diffPoly_coeff, Polynomial.coeff_zero] at hc
  exact hi₀ (sub_eq_zero.mp hc)

private theorem diffPoly_eval {d : ℕ} (x y : Fin d → ℚ) (q : ℚ) :
    (diffPoly x y).eval q =
      dotWeight (fun i => q ^ (i : ℕ)) x - dotWeight (fun i => q ^ (i : ℕ)) y := by
  dsimp [diffPoly, dotWeight]
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    sub_mul, Finset.sum_sub_distrib]

/-- **Constructive Linear Projection Embedding**:
For every dimension $d \in \mathbb{N}$ and every finite subset $S \subset \mathbb{Q}^d$, there exists
a linear functional `dotWeight w` that is injective on $S$. -/
theorem linear_embedding_injective_on_finset (d : ℕ) (S : Finset (Fin d → ℚ)) :
    ∃ w : Fin d → ℚ, Set.InjOn (dotWeight w) (S : Set (Fin d → ℚ)) := by
  classical
  let bad : Finset ℚ :=
    (S ×ˢ S).biUnion (fun p => if p.1 ≠ p.2 then (diffPoly p.1 p.2).roots.toFinset else ∅)
  let cands : Finset ℚ := (Finset.range (bad.card + 1)).image (fun n : ℕ => (n : ℚ))
  have hcands_card : cands.card = bad.card + 1 :=
    (Finset.card_image_of_injective _ Nat.cast_injective).trans (Finset.card_range _)
  have hnot_sub : ¬ cands ⊆ bad := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨q, hqcands, hqnotbad⟩
  refine ⟨fun i => q ^ (i : ℕ), ?_⟩
  intro x hx y hy heq
  by_contra hne
  have hp_mem : (x, y) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩
  have hroot : q ∈ (diffPoly x y).roots := by
    rw [Polynomial.mem_roots (diffPoly_ne_zero hne), Polynomial.IsRoot, diffPoly_eval, heq, sub_self]
  have hq_in_bad : q ∈ bad := by
    rw [Finset.mem_biUnion]
    refine ⟨(x, y), hp_mem, ?_⟩
    simp [hne, Multiset.mem_toFinset, hroot]
  exact hqnotbad hq_in_bad

end LinearEmbedding

section HighDimReduction

/-- **High-Dimensional Kakeya Direction-Slice Bottleneck**:
If a finite slope set $T \subset \mathbb{Q}$ admits exponent $\alpha$ with constant $C > 0$, then
in *every* dimension $d$, for every nonempty finite direction set $V \subset \mathbb{Q}^d$ and
every basepoint map $x : \mathbb{Q}^d \to \mathbb{Q}^d$, there exists $t \in T$ such that
$|V| \le C \cdot |\{x(v) + t v : v \in V\}|^\alpha$. -/
theorem high_dim_kakeya_direction_slice_bound {T : Finset ℚ} {α C : ℝ}
    (hbound : ∀ G : Finset (ℚ × ℚ), IsArithmeticKakeyaGraph G → G.Nonempty →
      ∃ t ∈ T, (G.card : ℝ) ≤ C * ((G.image (slopeProj t)).card : ℝ) ^ α)
    (d : ℕ) (V : Finset (Fin d → ℚ)) (hV : V.Nonempty)
    (x : (Fin d → ℚ) → (Fin d → ℚ)) :
    ∃ t ∈ T, (V.card : ℝ) ≤
      C * ((V.image (fun v i => x v i + t * v i)).card : ℝ) ^ α := by
  let S : Finset (Fin d → ℚ) :=
    V ∪ T.biUnion (fun t => V.image (fun v i => x v i + t * v i))
  obtain ⟨w, hw_inj⟩ := linear_embedding_injective_on_finset d S
  let φ : (Fin d → ℚ) → ℚ × ℚ := fun v => (dotWeight w (x v), dotWeight w v)
  have hw_V : Set.InjOn (dotWeight w) (V : Set (Fin d → ℚ)) :=
    hw_inj.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hφ_inj : Set.InjOn φ (V : Set (Fin d → ℚ)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    exact hw_V hv₁ hv₂ (Prod.mk.inj heq).2
  let G : Finset (ℚ × ℚ) := V.image φ
  have hG : IsArithmeticKakeyaGraph G := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨v₂, hv₂, rfl⟩
    dsimp [inftyProj, φ] at heq
    rw [hw_V hv₁ hv₂ heq]
  have hGne : G.Nonempty := hV.image φ
  have hGcard : G.card = V.card := Finset.card_image_of_injOn hφ_inj
  rcases hbound G hG hGne with ⟨t, htT, hcard_le⟩
  refine ⟨t, htT, ?_⟩
  have himg_eq : G.image (slopeProj t) =
      (V.image (fun v i => x v i + t * v i)).image (dotWeight w) := by
    ext z
    simp only [G, Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v, hv, ?_⟩
      dsimp [slopeProj, φ]
      exact dotWeight_add_smul w (x v) v t
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v, hv, ?_⟩
      dsimp [slopeProj, φ]
      exact (dotWeight_add_smul w (x v) v t).symm
  have himg_card : (G.image (slopeProj t)).card ≤
      (V.image (fun v i => x v i + t * v i)).card := by
    rw [himg_eq]
    exact Finset.card_image_le
  rw [hGcard] at hcard_le
  have himg_card_eq : (G.image (slopeProj t)).card =
      (V.image (fun v i => x v i + t * v i)).card := by
    rw [himg_eq]
    refine Finset.card_image_of_injOn (hw_inj.mono ?_)
    intro u hu
    exact Finset.mem_coe.mpr (Finset.mem_union_right V (Finset.mem_biUnion.mpr ⟨t, htT, hu⟩))
  rwa [himg_card_eq] at hcard_le

/-- Existence of $M$ shifts $s_0, \dots, s_{M-1} \in \mathbb{Q}$ whose $T$-translates $s_i + T$
are pairwise disjoint. -/
theorem separated_shifts_exist (T : Finset ℚ) (hT : T.Nonempty) (M : ℕ) :
    ∃ s : Fin M → ℚ, ∀ i₁ i₂ : Fin M, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
      s i₁ + t₁ = s i₂ + t₂ → i₁ = i₂ := by
  let Δ : ℚ := T.sup' hT id - T.inf' hT id + 1
  have hΔ_pos : 0 < Δ := by
    have hle : T.inf' hT id ≤ T.sup' hT id := by
      rcases hT with ⟨t₀, ht₀⟩
      exact le_trans (Finset.inf'_le id ht₀) (Finset.le_sup' id ht₀)
    linarith
  refine ⟨fun i => (i : ℚ) * Δ, ?_⟩
  intro i₁ i₂ t₁ ht₁ t₂ ht₂ heq
  have hdiff_lt : |t₂ - t₁| < Δ := by
    have h1_lo : T.inf' hT id ≤ t₁ := Finset.inf'_le id ht₁
    have h1_hi : t₁ ≤ T.sup' hT id := Finset.le_sup' id ht₁
    have h2_lo : T.inf' hT id ≤ t₂ := Finset.inf'_le id ht₂
    have h2_hi : t₂ ≤ T.sup' hT id := Finset.le_sup' id ht₂
    rw [abs_lt]
    constructor <;> linarith
  by_contra hne
  have hmul : ((i₁ : ℚ) - (i₂ : ℚ)) * Δ = t₂ - t₁ := by linear_combination heq
  have habs : |((i₁ : ℚ) - (i₂ : ℚ))| * Δ = |t₂ - t₁| := by
    rw [← abs_of_pos hΔ_pos, ← abs_mul, hmul]
  have hge1 : (1 : ℚ) ≤ |((i₁ : ℚ) - (i₂ : ℚ))| := by
    have hneZ : (i₁ : ℤ) ≠ (i₂ : ℤ) := by
      intro h
      exact hne (Fin.ext (by omega))
    have h1Z : (1 : ℤ) ≤ |(i₁ : ℤ) - (i₂ : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hneZ)
    exact_mod_cast h1Z
  have hgeΔ : Δ ≤ |t₂ - t₁| := by
    calc Δ = 1 * Δ := (one_mul Δ).symm
      _ ≤ |((i₁ : ℚ) - (i₂ : ℚ))| * Δ := mul_le_mul_of_nonneg_right hge1 hΔ_pos.le
      _ = |t₂ - t₁| := habs
  linarith

/-- **High-Dimensional Discrete Kakeya Volume Lower Bound**:
If $T \subset \mathbb{Q}$ admits slope exponent $\alpha > 0$ with constant $C > 0$, then every
finite $(d+1)$-dimensional Kakeya set $E \subset \mathbb{Q}^d \times \mathbb{Q}$ covering
directions $V \subset \mathbb{Q}^d$ across $M$ $T$-separated slices satisfies
$|E| \ge M \cdot (|V| / C)^{1/\alpha}$. -/
theorem high_dim_kakeya_volume_lower_bound {T : Finset ℚ} {α C : ℝ}
    (hC : 0 < C) (hα : 0 < α)
    (hbound : ∀ G : Finset (ℚ × ℚ), IsArithmeticKakeyaGraph G → G.Nonempty →
      ∃ t ∈ T, (G.card : ℝ) ≤ C * ((G.image (slopeProj t)).card : ℝ) ^ α)
    (d M : ℕ) (V : Finset (Fin d → ℚ)) (hV : V.Nonempty)
    (x : (Fin d → ℚ) → (Fin d → ℚ))
    (s : Fin M → ℚ)
    (hsep : ∀ i₁ i₂ : Fin M, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s i₁ + t₁ = s i₂ + t₂ → i₁ = i₂)
    (E : Finset ((Fin d → ℚ) × ℚ))
    (hE : ∀ i : Fin M, ∀ t ∈ T, ∀ v ∈ V,
      ((fun k => x v k + (s i + t) * v k), s i + t) ∈ E) :
    (M : ℝ) * ((V.card : ℝ) / C) ^ (1 / α) ≤ (E.card : ℝ) := by
  have hchoice : ∀ i : Fin M, ∃ t ∈ T,
      (V.card : ℝ) ≤
        C * ((V.image (fun v k => (x v k + s i * v k) + t * v k)).card : ℝ) ^ α :=
    fun i => high_dim_kakeya_direction_slice_bound hbound d V hV (fun v k => x v k + s i * v k)
  choose t htT hslice using hchoice
  let sliceFin : Fin M → Finset ((Fin d → ℚ) × ℚ) :=
    fun i => E.filter (fun p => p.2 = s i + t i)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) sliceFin := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have heq1 : p.2 = s i₁ + t i₁ := (Finset.mem_filter.mp hp₁).2
    have heq2 : p.2 = s i₂ + t i₂ := (Finset.mem_filter.mp hp₂).2
    exact hne (hsep i₁ i₂ (t i₁) (htT i₁) (t i₂) (htT i₂) (heq1.symm.trans heq2))
  have hsub_E : Finset.univ.biUnion sliceFin ⊆ E := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
    exact (Finset.mem_filter.mp hpi).1
  have hcard_sum : (∑ i : Fin M, (sliceFin i).card) ≤ E.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub_E
  have hslice_ge : ∀ i : Fin M, ((V.card : ℝ) / C) ^ (1 / α) ≤ ((sliceFin i).card : ℝ) := by
    intro i
    let img := V.image (fun v k => (x v k + s i * v k) + t i * v k)
    have himg_sub : img.image (fun y => (y, s i + t i)) ⊆ sliceFin i := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      have hpt := hE i (t i) (htT i) v hv
      have hcoord : (fun k => x v k + (s i + t i) * v k) =
          (fun k => x v k + s i * v k + t i * v k) := by
        ext k
        ring
      rwa [← hcoord]
    have himg_card : img.card ≤ (sliceFin i).card := by
      calc img.card = (img.image (fun y => (y, s i + t i))).card :=
            (Finset.card_image_of_injective img (fun y₁ y₂ h => (Prod.mk.inj h).1)).symm
        _ ≤ (sliceFin i).card := Finset.card_le_card himg_sub
    have hV_le : (V.card : ℝ) ≤ C * (img.card : ℝ) ^ α := hslice i
    have hdiv_le : (V.card : ℝ) / C ≤ (img.card : ℝ) ^ α :=
      (div_le_iff₀' hC).mpr hV_le
    have hrpow_le : ((V.card : ℝ) / C) ^ (1 / α) ≤ ((img.card : ℝ) ^ α) ^ (1 / α) :=
      Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
    have hrpow_eq : ((img.card : ℝ) ^ α) ^ (1 / α) = (img.card : ℝ) := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hα), Real.rpow_one]
    have himg_le_slice : (img.card : ℝ) ≤ ((sliceFin i).card : ℝ) := by
      exact_mod_cast himg_card
    linarith
  have hsum_ge : (M : ℝ) * ((V.card : ℝ) / C) ^ (1 / α) ≤ ∑ i : Fin M, ((sliceFin i).card : ℝ) := by
    calc (M : ℝ) * ((V.card : ℝ) / C) ^ (1 / α)
        = ∑ _i : Fin M, ((V.card : ℝ) / C) ^ (1 / α) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin M, ((sliceFin i).card : ℝ) := Finset.sum_le_sum (fun i _ => hslice_ge i)
  have hcard_sumR : (∑ i : Fin M, ((sliceFin i).card : ℝ)) ≤ (E.card : ℝ) := by
    exact_mod_cast hcard_sum
  linarith

/-- **Non-Weakening Reduction to Full Discrete $(d+1)$-Dimensional Kakeya Dimension**:
Assuming `KatzTaoArithmeticKakeyaConjecture`, for every dimension $d \in \mathbb{N}$ and every
$\delta > 0$, there exist a finite slope set $T \subset \mathbb{Q}$ and a constant $c > 0$ such
that for every $N \ge 1$, any finite Kakeya configuration $E \subset \mathbb{Q}^d \times \mathbb{Q}$
covering a direction set $V \subset \mathbb{Q}^d$ of size $N^d$ across $N$ $T$-separated slices
satisfies $|E| \ge c \cdot N^{d + 1 - \delta}$. -/
theorem katz_tao_implies_full_discrete_kakeya_dim
    (hKT : KatzTaoArithmeticKakeyaConjecture) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T : Finset ℚ) (c : ℝ), T.Nonempty ∧ 0 < c ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (V : Finset (Fin d → ℚ)), V.card = N ^ d →
          ∀ (x : (Fin d → ℚ) → (Fin d → ℚ)) (s : Fin N → ℚ),
            (∀ i₁ i₂ : Fin N, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s i₁ + t₁ = s i₂ + t₂ → i₁ = i₂) →
            ∀ (E : Finset ((Fin d → ℚ) × ℚ)),
              (∀ i : Fin N, ∀ t ∈ T, ∀ v ∈ V,
                ((fun k => x v k + (s i + t) * v k), s i + t) ∈ E) →
              c * (N : ℝ) ^ ((d + 1 : ℝ) - δ) ≤ (E.card : ℝ) := by
  let ε : ℝ := δ / ((d : ℝ) + 1)
  have hε : 0 < ε := by positivity
  rcases hKT ε hε with ⟨T, hT, C, hC, hbound⟩
  let α : ℝ := 1 + ε
  have hα : 0 < α := by positivity
  let c : ℝ := (1 / C) ^ (1 / α)
  have hc : 0 < c := by positivity
  refine ⟨T, c, hT, hc, ?_⟩
  intro N hN V hVcard x s hsep E hE
  have hVne : V.Nonempty := by
    rw [← Finset.card_pos, hVcard]
    exact pow_pos (by omega) d
  have hvol := high_dim_kakeya_volume_lower_bound hC hα hbound d N V hVne x s hsep E hE
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hV_eq : ((V.card : ℝ) / C) ^ (1 / α) = c * (N : ℝ) ^ ((d : ℝ) / α) := by
    rw [hVcard]
    push_cast
    rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    · simp [c, one_div]
    · rw [← Real.rpow_natCast (N : ℝ) d, ← Real.rpow_mul hNpos.le, mul_one_div]
  have h_exp_le : (d + 1 : ℝ) - δ ≤ 1 + (d : ℝ) / α := by
    have hd_eps : (d : ℝ) * ε ≤ δ * (1 + ε) := by
      have h1 : (d : ℝ) * ε ≤ ((d : ℝ) + 1) * ε := by nlinarith
      have h2 : ((d : ℝ) + 1) * ε = δ := by
        dsimp [ε]
        field_simp
      nlinarith
    have hdiv : (d : ℝ) * ε / (1 + ε) ≤ δ := (div_le_iff₀ hα).mpr hd_eps
    have h_id : (d : ℝ) - (d : ℝ) / (1 + ε) = (d : ℝ) * ε / (1 + ε) := by
      field_simp [ne_of_gt hα]
      ring
    linarith
  have hN_pow_le : (N : ℝ) ^ ((d + 1 : ℝ) - δ) ≤ (N : ℝ) ^ (1 + (d : ℝ) / α) :=
    Real.rpow_le_rpow_of_exponent_le hN1 h_exp_le
  have hN_split : (N : ℝ) ^ (1 + (d : ℝ) / α) = (N : ℝ) * (N : ℝ) ^ ((d : ℝ) / α) := by
    rw [Real.rpow_add hNpos, Real.rpow_one]
  calc c * (N : ℝ) ^ ((d + 1 : ℝ) - δ)
      ≤ c * (N : ℝ) ^ (1 + (d : ℝ) / α) := mul_le_mul_of_nonneg_left hN_pow_le hc.le
    _ = (N : ℝ) * (c * (N : ℝ) ^ ((d : ℝ) / α)) := by rw [hN_split]; ring
    _ = (N : ℝ) * ((V.card : ℝ) / C) ^ (1 / α) := by rw [hV_eq]
    _ ≤ (E.card : ℝ) := hvol

end HighDimReduction

end TruthMines.ArithmeticKakeyaConjecture
