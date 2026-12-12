import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Katz–Tao Arithmetic Kakeya Conjecture and High-Dimensional Kakeya Projection Bounds

Foundational definitions and unconditional baseline theorems for the **Katz–Tao Arithmetic Kakeya
Conjecture** (`aist-arithmetic-kakeya-conjecture`), finite-slope planar projection growth
$\kappa(T)$, and discretised high-dimensional Kakeya direction-set cardinality bounds over
$\mathbb{Q}$ and finite rings.
-/

set_option autoImplicit false

namespace TruthMines.ArithmeticKakeyaConjecture

/-- Planar slope projection $\pi_t(a, b) = a + t b$ over $\mathbb{Q}$. -/
def slopeProj (t : ℚ) (p : ℚ × ℚ) : ℚ :=
  p.1 + t * p.2

/-- Projection at infinity $\pi_\infty(a, b) = b$, injective on $G \subset \mathbb{Q}^2$ when
$G$ is the graph of a function $b \mapsto a(b)$. -/
def inftyProj (p : ℚ × ℚ) : ℚ :=
  p.2

/-- A finite subset $G \subset \mathbb{Q}^2$ is an **arithmetic Kakeya graph** if $\pi_\infty$
is injective on $G$ (equivalently, each vertical fiber over $b \in \pi_\infty(G)$ is a singleton). -/
def IsArithmeticKakeyaGraph (G : Finset (ℚ × ℚ)) : Prop :=
  Set.InjOn inftyProj (G : Set (ℚ × ℚ))

/-- A finite slope set $T \subset \mathbb{Q}$ admits **sum-difference / projection exponent**
$\alpha \in \mathbb{R}$ with constant $C > 0$ if every finite arithmetic Kakeya graph
$G \subset \mathbb{Q}^2$ satisfies $|G| \le C \cdot \max_{t \in T} |\pi_t(G)|^\alpha$
(implemented equivalently via $\exists t \in T,\; |G| \le C \cdot |\pi_t(G)|^\alpha$ when $T$ is
nonempty). -/
def AdmitsSlopeExponent (T : Finset ℚ) (α : ℝ) : Prop :=
  T.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
    ∀ G : Finset (ℚ × ℚ), IsArithmeticKakeyaGraph G → G.Nonempty →
      ∃ t ∈ T, (G.card : ℝ) ≤ C * ((G.image (slopeProj t)).card : ℝ) ^ α

/-- **The Katz–Tao Arithmetic Kakeya Conjecture**:
For every $\varepsilon > 0$, there exists a finite nonempty slope set $T \subset \mathbb{Q}$
admitting projection exponent $1 + \varepsilon$ (equivalently, $\inf_T \kappa(T) = 1$, which by
Bourgain and Katz–Tao implies the Minkowski and Hausdorff Kakeya conjectures in $\mathbb{R}^d$
for every dimension $d \ge 2$). -/
def KatzTaoArithmeticKakeyaConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : Finset ℚ, AdmitsSlopeExponent T (1 + ε)

/-- Every single slope fails below exponent $1$: taking $G = \{(0, b)\}$ at slope $t = 0$ (or
$G = \{(-t b, b)\}$ along the kernel fiber of $\pi_t$) collapses $\pi_t(G)$ to a singleton. -/
theorem card_image_slopeProj_fiber (t : ℚ) (B : Finset ℚ) (hB : B.Nonempty) :
    let G : Finset (ℚ × ℚ) := B.image (fun b => (-t * b, b))
    IsArithmeticKakeyaGraph G ∧ G.card = B.card ∧ (G.image (slopeProj t)).card = 1 := by
  intro G
  have hinj_mk : Function.Injective (fun b : ℚ => (-t * b, b)) := by
    intro b₁ b₂ h
    exact (Prod.mk.inj h).2
  refine ⟨?_, Finset.card_image_of_injective B hinj_mk, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨b₂, _, rfl⟩
    dsimp [inftyProj] at heq
    rw [heq]
  · have himg : G.image (slopeProj t) = {0} := by
      ext y
      simp only [G, Finset.mem_image, Finset.mem_singleton, exists_exists_and_eq_and]
      constructor
      · rintro ⟨b, _, rfl⟩
        unfold slopeProj
        ring
      · rintro rfl
        rcases hB with ⟨b₀, hb₀⟩
        refine ⟨b₀, hb₀, ?_⟩
        unfold slopeProj
        ring
    rw [himg, Finset.card_singleton]

/-- Two distinct slopes $t_1 \ne t_2$ determine every point of $\mathbb{Q}^2$, yielding the
unconditional Cauchy–Schwarz two-slope exponent $\kappa(\{t_1, t_2\}) \le 2$ (`AdmitsSlopeExponent {t₁, t₂} 2`). -/
theorem two_slope_product_bound {t₁ t₂ : ℚ} (hne : t₁ ≠ t₂) (G : Finset (ℚ × ℚ)) :
    G.card ≤ (G.image (slopeProj t₁)).card * (G.image (slopeProj t₂)).card := by
  let φ : ℚ × ℚ → ℚ × ℚ := fun p => (slopeProj t₁ p, slopeProj t₂ p)
  have hφ_inj : Set.InjOn φ (G : Set (ℚ × ℚ)) := by
    intro p₁ _ p₂ _ hEq
    have h1 : p₁.1 + t₁ * p₁.2 = p₂.1 + t₁ * p₂.2 := (Prod.mk.inj hEq).1
    have h2 : p₁.1 + t₂ * p₁.2 = p₂.1 + t₂ * p₂.2 := (Prod.mk.inj hEq).2
    have hsub : (t₁ - t₂) * (p₁.2 - p₂.2) = 0 := by linear_combination h1 - h2
    have hdt : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
    have hp2 : p₁.2 = p₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hdt)
    have hp1 : p₁.1 = p₂.1 := by linear_combination h1 - t₁ * hp2
    exact Prod.ext hp1 hp2
  have hsub_prod : G.image φ ⊆ (G.image (slopeProj t₁)) ×ˢ (G.image (slopeProj t₂)) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc G.card = (G.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
    _ ≤ ((G.image (slopeProj t₁)) ×ˢ (G.image (slopeProj t₂))).card := Finset.card_le_card hsub_prod
    _ = (G.image (slopeProj t₁)).card * (G.image (slopeProj t₂)).card := Finset.card_product _ _

/-- Two distinct slopes yield `AdmitsSlopeExponent {t₁, t₂} 2` with constant $C = 1$. -/
theorem admitsSlopeExponent_two_slopes {t₁ t₂ : ℚ} (hne : t₁ ≠ t₂) :
    AdmitsSlopeExponent {t₁, t₂} 2 := by
  refine ⟨⟨t₁, Finset.mem_insert_self t₁ {t₂}⟩, 1, one_pos, ?_⟩
  intro G _ _
  have hprod := two_slope_product_bound hne G
  let n₁ := (G.image (slopeProj t₁)).card
  let n₂ := (G.image (slopeProj t₂)).card
  rcases le_total n₁ n₂ with h | h
  · refine ⟨t₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂), ?_⟩
    have hle : G.card ≤ n₂ ^ 2 := by
      calc G.card ≤ n₁ * n₂ := hprod
        _ ≤ n₂ * n₂ := Nat.mul_le_mul_right n₂ h
        _ = n₂ ^ 2 := (sq n₂).symm
    have hleR : (G.card : ℝ) ≤ (n₂ : ℝ) ^ (2 : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hle
      simpa using this
    simpa [one_mul] using hleR
  · refine ⟨t₁, Finset.mem_insert_self t₁ {t₂}, ?_⟩
    have hle : G.card ≤ n₁ ^ 2 := by
      calc G.card ≤ n₁ * n₂ := hprod
        _ ≤ n₁ * n₁ := Nat.mul_le_mul_left n₁ h
        _ = n₁ ^ 2 := (sq n₁).symm
    have hleR : (G.card : ℝ) ≤ (n₁ : ℝ) ^ (2 : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hle
      simpa using this
    simpa [one_mul] using hleR

/-- Monotonicity of `AdmitsSlopeExponent` in the slope set $T$. -/
theorem admitsSlopeExponent_mono {T₁ T₂ : Finset ℚ} {α : ℝ} (hsub : T₁ ⊆ T₂)
    (h : AdmitsSlopeExponent T₁ α) : AdmitsSlopeExponent T₂ α := by
  rcases h with ⟨⟨t₀, ht₀⟩, C, hC, hbound⟩
  refine ⟨⟨t₀, hsub ht₀⟩, C, hC, ?_⟩
  intro G hG hGne
  rcases hbound G hG hGne with ⟨t, ht, hle⟩
  exact ⟨t, hsub ht, hle⟩

/-- Monotonicity of `AdmitsSlopeExponent` in the exponent $\alpha$. -/
theorem admitsSlopeExponent_mono_exp {T : Finset ℚ} {α β : ℝ} (hle : α ≤ β)
    (h : AdmitsSlopeExponent T α) : AdmitsSlopeExponent T β := by
  rcases h with ⟨hT, C, hC, hbound⟩
  refine ⟨hT, C, hC, ?_⟩
  intro G hG hGne
  rcases hbound G hG hGne with ⟨t, ht, hcard⟩
  refine ⟨t, ht, le_trans hcard ?_⟩
  have himg_pos : (1 : ℝ) ≤ ((G.image (slopeProj t)).card : ℝ) := by
    exact_mod_cast (Finset.Nonempty.card_pos (hGne.image (slopeProj t)))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le himg_pos hle) hC.le

/-- Affine invariance of `AdmitsSlopeExponent`: for $a \ne 0$ and $c \in \mathbb{Q}$,
$\kappa(a T + c) = \kappa(T)$. -/
theorem admitsSlopeExponent_affine {T : Finset ℚ} {α : ℝ} {a c : ℚ} (ha : a ≠ 0)
    (h : AdmitsSlopeExponent T α) :
    AdmitsSlopeExponent (T.image (fun t => a * t + c)) α := by
  rcases h with ⟨⟨t₀, ht₀⟩, C, hC, hbound⟩
  refine ⟨⟨a * t₀ + c, Finset.mem_image_of_mem _ ht₀⟩, C, hC, ?_⟩
  intro G hG hGne
  let ψ : ℚ × ℚ → ℚ × ℚ := fun p => (p.1 + c * p.2, a * p.2)
  have hψ_inj : Function.Injective ψ := by
    intro p₁ p₂ heq
    have h2 : a * p₁.2 = a * p₂.2 := (Prod.mk.inj heq).2
    have hp2 : p₁.2 = p₂.2 := mul_left_cancel₀ ha h2
    have h1 : p₁.1 + c * p₁.2 = p₂.1 + c * p₂.2 := (Prod.mk.inj heq).1
    have hp1 : p₁.1 = p₂.1 := by linear_combination h1 - c * hp2
    exact Prod.ext hp1 hp2
  let G' : Finset (ℚ × ℚ) := G.image ψ
  have hG' : IsArithmeticKakeyaGraph G' := by
    intro q₁ hq₁ q₂ hq₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hq₁) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hq₂) with ⟨p₂, hp₂, rfl⟩
    dsimp [inftyProj, ψ] at heq
    have hp2 : p₁.2 = p₂.2 := mul_left_cancel₀ ha heq
    have hp12 : p₁ = p₂ := hG hp₁ hp₂ hp2
    rw [hp12]
  have hG'ne : G'.Nonempty := hGne.image ψ
  rcases hbound G' hG' hG'ne with ⟨t, ht, hcard⟩
  refine ⟨a * t + c, Finset.mem_image_of_mem _ ht, ?_⟩
  have hGcard : G'.card = G.card := Finset.card_image_of_injective G hψ_inj
  have himg_eq : G'.image (slopeProj t) = G.image (slopeProj (a * t + c)) := by
    ext z
    simp only [G', Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      dsimp [slopeProj, ψ]
      ring
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      dsimp [slopeProj, ψ]
      ring
  rw [hGcard, himg_eq] at hcard
  exact hcard

end TruthMines.ArithmeticKakeyaConjecture
