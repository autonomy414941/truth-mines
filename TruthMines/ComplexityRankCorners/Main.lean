module

public import TruthMines.ComplexityRankCorners.Split
public import TruthMines.ComplexityRankCorners.Transport
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Complexity rank at most one passes to corners

This answers Question 6.7 of Jaime and Willett for `α = 1`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace TruthMines.ComplexityRankCorners

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-! ### Scalar sequences -/

/-- A bounded sequence of scalars. -/
def scal (l : ℕ → ℂ) (h : ∀ n, ‖l n‖ ≤ 1) : BSeq A :=
  BSeq.of (fun n => l n • 1) ‖(1 : A)‖ fun n => by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (h n)

theorem scal_comm {l : ℕ → ℂ} (h : ∀ n, ‖l n‖ ≤ 1) (q : Q A) :
    cls (scal l h) * q = q * cls (scal l h) := by
  obtain ⟨a, rfl⟩ := cls_surjective q
  rw [← map_mul, ← map_mul]
  refine congrArg cls (Subtype.ext (funext fun n => ?_))
  change l n • (1 : A) * a.1 n = a.1 n * l n • (1 : A)
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem scal_mem {l : ℕ → ℂ} (h : ∀ n, ‖l n‖ ≤ 1) (S : ℕ → StarSubalgebra ℂ A) :
    cls (scal l h) ∈ asympRing S :=
  cls_mem_asympRing fun n => (S n).smul_mem (one_mem _) (l n)

/-! ### Approximation and membership -/

theorem mem_asympRing_of_approx {S : ℕ → StarSubalgebra ℂ A} {a : BSeq A} {r : ℝ}
    (h : ∀ n : ℕ, ∃ c ∈ S n, ‖a.1 n - c‖ ≤ r * (1 / ((n : ℝ) + 1))) : cls a ∈ asympRing S := by
  choose c hc hac using h
  have hlim : Tendsto (fun n : ℕ => r * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  obtain ⟨s, hs⟩ := a.2
  have hr : 0 ≤ r := by
    have := (norm_nonneg _).trans (hac 0)
    simpa using this
  have hb : ∀ n, ‖c n‖ ≤ s + r := fun n => by
    have h1 : ‖c n‖ ≤ ‖a.1 n‖ + ‖a.1 n - c n‖ := by
      calc ‖c n‖ = ‖a.1 n - (a.1 n - c n)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have h2 : r * (1 / ((n : ℝ) + 1)) ≤ r :=
      mul_le_of_le_one_right hr (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith [hs n, hac n]
  refine ⟨BSeq.of c _ hb, hc, Eq.symm ?_⟩
  rw [cls_eq]
  exact squeeze_zero_norm hac hlim

theorem asympRing_le {S T : ℕ → StarSubalgebra ℂ A}
    (h : ∀ n : ℕ, ∀ e ∈ S n, ‖e‖ ≤ 1 → ∃ c ∈ T n, ‖e - c‖ < 1 / ((n : ℝ) + 1)) :
    asympRing S ≤ asympRing T := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, hs⟩ := a.2
  set r : ℝ := max s 1
  have hr : 0 < r := lt_max_of_lt_right one_pos
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine mem_asympRing_of_approx (r := r) fun n => ?_
  obtain ⟨c, hc, hac⟩ := h n ((r : ℂ)⁻¹ • a.1 n) ((S n).smul_mem (ha n) _) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_le_iff₀ hr, mul_one]
    exact (hs n).trans (le_max_left _ _))
  refine ⟨(r : ℂ) • c, (T n).smul_mem hc _, ?_⟩
  have e : a.1 n - (r : ℂ) • c = (r : ℂ) • ((r : ℂ)⁻¹ • a.1 n - c) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr', one_smul]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  gcongr

/-! ### Exact projections -/

theorem exists_proj_mem {z : Q A} (hsa : IsSA z) (hz : z * z = z) {S : ℕ → StarSubalgebra ℂ A}
    (hS : ∀ n, FiniteDimensional ℂ (S n)) (hm : z ∈ asympRing S) :
    ∃ e : BSeq A, (∀ n, IsStarProjection (e.1 n)) ∧ cls e = z ∧ ∀ n, e.1 n ∈ S n := by
  obtain ⟨a, ha, haS, rfl⟩ := hsa.exists_mem hm
  obtain ⟨e, he, hea, heS, -⟩ := exists_projections ha hz
  have := hS
  exact ⟨e, he, hea, fun n => heS (S n) (isClosed_of_finiteDimensional _) n (haS n)⟩

theorem exists_proj_below {z : Q A} (hsa : IsSA z) (hz : z * z = z) {g : BSeq A}
    (hg : ∀ n, IsStarProjection (g.1 n)) (h1 : cls g * z = z) (h2 : z * cls g = z) :
    ∃ e : BSeq A, (∀ n, IsStarProjection (e.1 n)) ∧ cls e = z ∧
      (∀ n, g.1 n * e.1 n = e.1 n) ∧ ∀ n, e.1 n * g.1 n = e.1 n := by
  obtain ⟨a, ha, rfl⟩ := hsa
  have hb : cls (g * a * g) = cls a := by rw [map_mul, map_mul, h1, h2]
  have hgg := fun n => (hg n).isIdempotentElem.eq
  obtain ⟨e, he, hea, -, hge⟩ := exists_projections (a := g * a * g) (fun n => by
    change star (g.1 n * a.1 n * g.1 n) = g.1 n * a.1 n * g.1 n
    rw [star_mul, star_mul, (hg n).isSelfAdjoint.star_eq, (ha n).star_eq, mul_assoc])
    (by rw [hb, hz])
  have h3 := fun n => hge n (g.1 n)
    (by change g.1 n * (g.1 n * a.1 n * g.1 n) = g.1 n * a.1 n * g.1 n
        rw [← mul_assoc, ← mul_assoc, hgg])
    (by change g.1 n * a.1 n * g.1 n * g.1 n = g.1 n * a.1 n * g.1 n
        rw [mul_assoc, hgg])
  exact ⟨e, he, hea.trans hb, fun n => (h3 n).1, fun n => (h3 n).2⟩

/-! ### Asymptotic corners -/

theorem mem_corner {S : ℕ → StarSubalgebra ℂ A} {e u r s : BSeq A} (hu : cls u = 1) {q : Q A}
    (hq : q ∈ asympRing S) {l m : ℕ → ℂ} (hl : ∀ n, ‖l n‖ ≤ 1) (hm : ∀ n, ‖m n‖ ≤ 1) :
    cls e * q * cls e + cls (scal l hl) * cls r + cls (scal m hm) * cls s ∈
      Asymp fun n => cornerSet (S n) (e.1 n) (u.1 n) (r.1 n) (s.1 n) := by
  obtain ⟨a, ha, rfl⟩ := hq
  have hu' : cls (adj u) = 1 := by
    have h1 : cls u = cls (1 : BSeq A) := by rw [hu, map_one]
    rw [cls_adj h1, ← map_one cls]
    exact congrArg cls (Subtype.ext (funext fun n => star_one A))
  refine ⟨u * (e * a * e) * adj u + scal l hl * r + scal m hm * s, fun n =>
    ⟨a.1 n, ha n, l n, m n, ?_⟩, ?_⟩
  · change u.1 n * (e.1 n * a.1 n * e.1 n) * star (u.1 n) + l n • (1 : A) * r.1 n +
      m n • (1 : A) * s.1 n = _
    rw [smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]
  · simp only [map_add, map_mul, hu, hu', one_mul, mul_one]

/-- The form without scalar sequences. -/
theorem mem_corner' {S : ℕ → StarSubalgebra ℂ A} {e u r s : BSeq A} (hu : cls u = 1) {q : Q A}
    (hq : q ∈ asympRing S) (h : cls e * q * cls e = q) :
    q ∈ Asymp fun n => cornerSet (S n) (e.1 n) (u.1 n) (r.1 n) (s.1 n) := by
  have h0 : cls (scal (fun _ => 0) (by simp) : BSeq A) = 0 := by
    rw [← map_zero cls]
    exact congrArg cls (Subtype.ext (funext fun n => zero_smul ℂ (1 : A)))
  have := mem_corner (e := e) (r := r) (s := s) hu hq (l := fun _ => 0) (m := fun _ => 0) (by simp)
    (by simp)
  rwa [h0, zero_mul, zero_mul, add_zero, add_zero, h] at this

theorem exists_contraction {a c : BSeq A} (hc : ∀ n, ‖c.1 n‖ ≤ 1) (h : cls a = cls c) :
    ∃ b : BSeq A, (∀ n, ‖b.1 n‖ ≤ 1) ∧ cls b = cls a ∧ ∀ n, ∃ t : ℂ, b.1 n = t • a.1 n := by
  have key : ∀ n, ∃ b : A, ‖b‖ ≤ 1 ∧ ‖b - a.1 n‖ ≤ ‖a.1 n - c.1 n‖ ∧ ∃ t : ℂ, b = t • a.1 n := by
    intro n
    rcases le_or_gt ‖a.1 n‖ 1 with h1 | h1
    · exact ⟨a.1 n, h1, by simp, 1, (one_smul _ _).symm⟩
    · have h0 : 0 < ‖a.1 n‖ := one_pos.trans h1
      refine ⟨((‖a.1 n‖⁻¹ : ℝ) : ℂ) • a.1 n, ?_, ?_, _, rfl⟩
      · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · have e : ((‖a.1 n‖⁻¹ : ℝ) : ℂ) • a.1 n - a.1 n = ((‖a.1 n‖⁻¹ - 1 : ℝ) : ℂ) • a.1 n := by
          push_cast; rw [sub_smul, one_smul]
        rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
          rw [sub_nonpos]; exact inv_le_one_of_one_le₀ h1.le), neg_sub, sub_mul,
          inv_mul_cancel₀ h0.ne', one_mul]
        linarith [norm_sub_norm_le (a.1 n) (c.1 n), hc n]
  choose b hb hba ht using key
  refine ⟨BSeq.of b 1 hb, hb, ?_, ht⟩
  rw [cls_eq_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact (hba n).trans_lt hn

theorem cornerSet_smul {S : StarSubalgebra ℂ A} {e u r s y : A} (hy : y ∈ cornerSet S e u r s)
    (t : ℂ) : t • y ∈ cornerSet S e u r s := by
  obtain ⟨x, hx, l, m, rfl⟩ := hy
  refine ⟨t • x, S.smul_mem hx t, t * l, t * m, ?_⟩
  simp only [smul_add, smul_smul, mul_smul_comm, smul_mul_assoc]

/-- The class of a bounded sequence in the unit balls of the corner algebras of `E n`. -/
theorem exists_class_form {E : ℕ → StarSubalgebra ℂ A} {e u r s : BSeq A}
    (he : ∀ n, IsStarProjection (e.1 n)) (heE : ∀ n, e.1 n ∈ E n)
    (hu : ∀ n, star (u.1 n) * u.1 n = 1) (hu1 : cls u = 1) (hr : ∀ n, IsStarProjection (r.1 n))
    (hs : ∀ n, IsStarProjection (s.1 n)) (hrs : ∀ n, r.1 n * s.1 n = 0) {a : BSeq A}
    (ha1 : ∀ n, ‖a.1 n‖ ≤ 1)
    (ha : ∀ n, a.1 n = 0 ∨ u.1 n * e.1 n * star (u.1 n) * r.1 n = 0 ∧
      u.1 n * e.1 n * star (u.1 n) * s.1 n = 0 ∧
      a.1 n ∈ cornerSet (E n) (e.1 n) (u.1 n) (r.1 n) (s.1 n)) :
    ∃ q ∈ asympRing E, cls e * q * cls e = q ∧ ∃ (l m : ℕ → ℂ) (hl : ∀ n, ‖l n‖ ≤ 1)
      (hm : ∀ n, ‖m n‖ ≤ 1), cls a = q + cls (scal l hl) * cls r + cls (scal m hm) * cls s := by
  have key : ∀ n, ∃ x ∈ E n, ‖x‖ ≤ 1 ∧ e.1 n * x * e.1 n = x ∧ ∃ l m : ℂ, ‖l‖ ≤ 1 ∧ ‖m‖ ≤ 1 ∧
      a.1 n = u.1 n * x * star (u.1 n) + l • r.1 n + m • s.1 n := by
    intro n
    rcases ha n with h | ⟨h1, h2, h3⟩
    · exact ⟨0, zero_mem _, by simp, by simp, 0, 0, by simp, by simp, by simp [h]⟩
    · exact exists_normal_form (he n) (heE n) (hu n) (hr n) (hs n) (hrs n) h1 h2 h3 (ha1 n)
  choose x hx hx1 hex l m hl hm hal using key
  have hu' : cls (adj u) = 1 := by
    have h1 : cls u = cls (1 : BSeq A) := by rw [hu1, map_one]
    rw [cls_adj h1, ← map_one cls]
    exact congrArg cls (Subtype.ext (funext fun n => star_one A))
  refine ⟨cls (BSeq.of x 1 hx1), cls_mem_asympRing hx, ?_, l, m, hl, hm, ?_⟩
  · rw [← map_mul, ← map_mul]
    exact congrArg cls (Subtype.ext (funext hex))
  · have h1 : a = u * BSeq.of x 1 hx1 * adj u + scal l hl * r + scal m hm * s := by
      refine Subtype.ext (funext fun n => ?_)
      change a.1 n = u.1 n * x n * star (u.1 n) + l n • (1 : A) * r.1 n + m n • (1 : A) * s.1 n
      rw [smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, hal n]
    rw [h1]
    simp only [map_add, map_mul, hu1, hu', one_mul, mul_one]

/-! ### The main theorem -/

/-- **Complexity rank at most one passes to corners.** Here `B` is identified with the corner
`φ(1) A φ(1)` by an injective star homomorphism `φ : B → A`. -/
theorem ComplexityRankLEOne.of_hereditary (φ : B →⋆ₙₐ[ℂ] A) (hφ : Function.Injective φ)
    (hr : ∀ a, φ 1 * a * φ 1 ∈ Set.range φ) (hA : ComplexityRankLEOne A) :
    ComplexityRankLEOne B := by
  classical
  intro X ε hε
  have hp : IsStarProjection (φ 1) :=
    ⟨by rw [IsIdempotentElem, ← map_mul, one_mul], by rw [isSelfAdjoint_iff, ← map_star, star_one]⟩
  have hpp : φ 1 * φ 1 = φ 1 := hp.isIdempotentElem.eq
  choose C D E h hCf hDf hEf hhE hhpos hhle hX hball using fun n : ℕ =>
    hA (insert (φ 1) (X.image φ)) (1 / ((n : ℝ) + 1)) (by positivity)
  let hs : SA A := ⟨h, fun n => by
    obtain ⟨k, hk⟩ := hhpos n
    rw [hk]; exact .star_mul_self k, hhle⟩
  have hEC : asympRing E ≤ asympRing C := asympRing_le fun n e he h1 => (hball n e he h1).1
  have hED : asympRing E ≤ asympRing D := asympRing_le fun n e he h1 => (hball n e he h1).2
  let Xq : Set (Q A) := {q | ∃ y ∈ insert (φ 1) (X.image φ), q = cls (const y)}
  have hXφ : ∀ y ∈ insert (φ 1) (X.image φ), φ 1 * y = y ∧ y * φ 1 = y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨hpp, hpp⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← map_mul, ← map_mul, one_mul, mul_one]
      exact ⟨rfl, rfl⟩
  obtain ⟨z₁, z₂, F, G, S⟩ := exists_split hEf hEC hED hs hhE hp (X := Xq)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul, cls_eq]
      exact squeeze_zero_norm (fun n => (hX n y hy).1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_mul]
      refine mem_asympRing_of_approx (r := 1) fun n => ?_
      obtain ⟨c, hc, h1⟩ := (hX n y hy).2.1
      exact ⟨c, hc, by rw [one_mul]; exact h1.le⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_one cls, ← map_sub, ← map_mul]
      refine mem_asympRing_of_approx (r := 1) fun n => ?_
      obtain ⟨c, hc, h1⟩ := (hX n y hy).2.2.1
      exact ⟨c, hc, by rw [one_mul]; exact h1.le⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_one cls, ← map_sub, ← map_mul, ← map_mul]
      refine mem_asympRing_of_approx (r := 1) fun n => ?_
      obtain ⟨c, hc, h1⟩ := (hX n y hy).2.2.2
      exact ⟨c, hc, by rw [one_mul]; exact h1.le⟩)
    ⟨_, Finset.mem_insert_self _ _, rfl⟩
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul]
      exact ⟨congrArg cls (Subtype.ext (funext fun _ => (hXφ y hy).1)),
        congrArg cls (Subtype.ext (funext fun _ => (hXφ y hy).2))⟩)
  set P : Q A := cls (const (φ 1)) with hP
  have hPP : P * P = P := by
    rw [hP, ← map_mul]; exact congrArg cls (Subtype.ext (funext fun _ => hpp))
  have hPsa : IsSA P := ⟨const (φ 1), fun _ => hp.isSelfAdjoint, rfl⟩
  have z12 : z₁ * z₂ = z₂ := by rw [← S.G₂, ← mul_assoc, S.G₁']
  have z21 : z₂ * z₁ = z₂ := by rw [← S.G₂', mul_assoc, S.G₁]
  have hPz₂ : P * z₂ = z₂ := by rw [← z12, ← mul_assoc, S.left₁]
  have hz₂P : z₂ * P = z₂ := by rw [← z21, mul_assoc, S.right₁]
  have hPG : P * G = G := by rw [← S.G₁', ← mul_assoc, S.left₁]
  have hGP : G * P = G := by rw [← S.G₁, mul_assoc, S.right₁]
  -- exact projections
  obtain ⟨p₁, hp₁, hp₁c, h01, h10⟩ := exists_proj_below S.sa₁ S.idem₁ (g := const (φ 1))
    (fun _ => hp) S.left₁ S.right₁
  obtain ⟨p₂, hp₂, hp₂c, h12, h21⟩ := exists_proj_below S.sa₂ S.idem₂ (g := p₁) hp₁
    (by rw [hp₁c, z12]) (by rw [hp₁c, z21])
  simp only [const_apply] at h01 h10
  have h02 : ∀ n, φ 1 * p₂.1 n = p₂.1 n := fun n => by rw [← h12 n, ← mul_assoc, h01]
  have h20 : ∀ n, p₂.1 n * φ 1 = p₂.1 n := fun n => by rw [← h21 n, mul_assoc, h10]
  have h11 := fun n => (hp₁ n).isIdempotentElem.eq
  have h22 := fun n => (hp₂ n).isIdempotentElem.eq
  obtain ⟨eC, heC, heCc, heCm⟩ := exists_proj_mem S.sa₁ S.idem₁ hCf S.memC₁
  obtain ⟨eD, heD, heDc, heDm⟩ := exists_proj_mem (hPsa.sub S.sa₂)
    (by rw [sub_mul, mul_sub, mul_sub, hPP, hPz₂, hz₂P, S.idem₂]; abel) hDf S.memD₂
  obtain ⟨eE, heE, heEc, heEm⟩ := exists_proj_mem (S.sa₁.sub S.sa₂)
    (by rw [sub_mul, mul_sub, mul_sub, z12, z21, S.idem₁, S.idem₂]; abel) hEf S.memE
  have hq₁ : ∀ n, IsStarProjection ((const (φ 1) - p₁).1 n) := fun n =>
    (hp₁ n).sub_of_mul_eq_right hp (h01 n)
  have hq₂ : ∀ n, IsStarProjection ((const (φ 1) - p₂).1 n) := fun n =>
    (hp₂ n).sub_of_mul_eq_right hp (h02 n)
  have hq₃ : ∀ n, IsStarProjection ((p₁ - p₂).1 n) := fun n =>
    (hp₂ n).sub_of_mul_eq_right (hp₁ n) (h12 n)
  obtain ⟨uC, huC, huC1, relC⟩ := exists_conjs heC hp₁ (heCc.trans hp₁c.symm)
  obtain ⟨uD, huD, huD1, relD⟩ := exists_conjs heD hq₂ (by rw [heDc, map_sub, hp₂c])
  obtain ⟨uE, huE, huE1, relE⟩ := exists_conjs heE hq₃ (by rw [heEc, map_sub, hp₁c, hp₂c])
  let SC : ℕ → Set A := fun n =>
    cornerSet (C n) (eC.1 n) (uC.1 n) ((const (φ 1) - p₁).1 n) ((0 : BSeq A).1 n)
  let SD : ℕ → Set A := fun n =>
    cornerSet (D n) (eD.1 n) (uD.1 n) (p₂.1 n) ((0 : BSeq A).1 n)
  let SE : ℕ → Set A := fun n =>
    cornerSet (E n) (eE.1 n) (uE.1 n) (p₂.1 n) ((const (φ 1) - p₁).1 n)
  have ort : ∀ n, p₂.1 n * (const (φ 1) - p₁).1 n = 0 := fun n => by
    change p₂.1 n * (φ 1 - p₁.1 n) = 0
    rw [mul_sub, h20, h21, sub_self]
  have relE' : ∀ n, uE.1 n * eE.1 n * star (uE.1 n) = (p₁ - p₂).1 n →
      uE.1 n * eE.1 n * star (uE.1 n) * p₂.1 n = 0 ∧
      uE.1 n * eE.1 n * star (uE.1 n) * (const (φ 1) - p₁).1 n = 0 := fun n hn => by
    rw [hn]
    change (p₁.1 n - p₂.1 n) * p₂.1 n = 0 ∧ (p₁.1 n - p₂.1 n) * (φ 1 - p₁.1 n) = 0
    constructor
    · rw [sub_mul, h12, h22, sub_self]
    · rw [sub_mul, mul_sub, mul_sub, h10, h20, h11, h21, sub_self, sub_self, sub_self]
  -- the unit ball of `E'`
  let SE' : ℕ → Set A := fun n =>
    {y | y = 0 ∨ uE.1 n * eE.1 n * star (uE.1 n) = (p₁ - p₂).1 n ∧ y ∈ SE n}
  have form : ∀ a : BSeq A, (∀ n, a.1 n ∈ SE' n) → (∀ n, ‖a.1 n‖ ≤ 1) →
      ∃ q ∈ asympRing E, (z₁ - z₂) * q * (z₁ - z₂) = q ∧ ∃ (l m : ℕ → ℂ) (hl : ∀ n, ‖l n‖ ≤ 1)
        (hm : ∀ n, ‖m n‖ ≤ 1),
        cls a = q + cls (scal l hl) * z₂ + cls (scal m hm) * (P - z₁) := by
    intro a ha ha1
    have := exists_class_form (r := p₂) (s := const (φ 1) - p₁) heE heEm (fun n => (huE n).1) huE1
      hp₂ hq₁ ort ha1 fun n => (ha n).imp id fun h => ⟨(relE' n h.1).1, (relE' n h.1).2, h.2⟩
    rwa [heEc, map_sub, hp₁c, hp₂c] at this
  have one0 : ∀ n : ℕ, ‖(fun _ => (0 : ℂ) : ℕ → ℂ) n‖ ≤ 1 := by simp
  have ballC : ∀ᶠ n in atTop, ∀ e ∈ SE' n, ‖e‖ ≤ 1 → ∃ c ∈ SC n, ‖e - c‖ < ε := by
    refine eventually_forall_ball (S := SE') (T := SC) (fun n => Or.inl rfl) (fun a ha ha1 => ?_) hε
    obtain ⟨q, hq, hzq, l, m, hl, hm, h1⟩ := form a ha ha1
    have h2 := mem_corner (e := eC) (r := const (φ 1) - p₁) (s := 0) huC1
      (add_mem (hEC hq) (mul_mem (scal_mem hl C) S.memC₂)) hm one0
    rw [heCc, map_sub, hp₁c, map_zero, mul_zero, add_zero] at h2
    have h3 : z₁ * (q + cls (scal l hl) * z₂) * z₁ = q + cls (scal l hl) * z₂ := by
      have h4 : z₁ * q * z₁ = q := by
        calc _ = z₁ * (z₁ - z₂) * q * ((z₁ - z₂) * z₁) := by
              nth_rewrite 1 [← hzq]; simp only [mul_assoc]
          _ = _ := by rw [mul_sub, sub_mul z₁ z₂ z₁, S.idem₁, z12, z21, hzq]
      rw [mul_add, add_mul, h4, ← mul_assoc z₁, ← scal_comm, mul_assoc _ z₁, z12, mul_assoc, z21]
    rw [h3] at h2
    rw [h1]
    exact h2
  have ballD : ∀ᶠ n in atTop, ∀ e ∈ SE' n, ‖e‖ ≤ 1 → ∃ c ∈ SD n, ‖e - c‖ < ε := by
    refine eventually_forall_ball (S := SE') (T := SD) (fun n => Or.inl rfl) (fun a ha ha1 => ?_) hε
    obtain ⟨q, hq, hzq, l, m, hl, hm, h1⟩ := form a ha ha1
    have h2 := mem_corner (e := eD) (r := p₂) (s := 0) huD1
      (add_mem (hED hq) (mul_mem (scal_mem hm D) S.memD₁)) hl one0
    rw [heDc, hp₂c, map_zero, mul_zero, add_zero] at h2
    have h3 : (P - z₂) * (q + cls (scal m hm) * (P - z₁)) * (P - z₂) =
        q + cls (scal m hm) * (P - z₁) := by
      have h4 : (P - z₂) * q * (P - z₂) = q := by
        have e1 : (P - z₂) * (z₁ - z₂) = z₁ - z₂ := by
          rw [sub_mul, mul_sub, mul_sub, S.left₁, hPz₂, z21, S.idem₂, sub_self, sub_zero]
        have e2 : (z₁ - z₂) * (P - z₂) = z₁ - z₂ := by
          rw [sub_mul, mul_sub, mul_sub, S.right₁, hz₂P, z12, S.idem₂, sub_self, sub_zero]
        calc _ = (P - z₂) * (z₁ - z₂) * q * ((z₁ - z₂) * (P - z₂)) := by
              nth_rewrite 1 [← hzq]; simp only [mul_assoc]
          _ = _ := by rw [e1, e2, hzq]
      have e3 : (P - z₂) * (P - z₁) = P - z₁ := by
        rw [sub_mul, mul_sub, mul_sub, hPP, S.left₁, hz₂P, z21, sub_self, sub_zero]
      have e4 : (P - z₁) * (P - z₂) = P - z₁ := by
        rw [sub_mul, mul_sub, mul_sub, hPP, hPz₂, S.right₁, z12]; abel
      rw [mul_add, add_mul, h4, ← mul_assoc (P - z₂), ← scal_comm, mul_assoc _ (P - z₂), e3,
        mul_assoc, e4]
    rw [h3] at h2
    rw [h1, add_right_comm]
    exact h2
  -- the new positive contraction
  obtain ⟨c, hcs, hc1, hcG⟩ := S.lift
  have hGE : G ∈ Asymp SE := by
    have h1 := mem_corner (e := eE) (r := p₂) (s := const (φ 1) - p₁) huE1 S.memF
      (l := fun _ => 1) (m := fun _ => 0) (by simp) one0
    have e0 : cls (scal (fun _ => 0) one0 : BSeq A) = 0 := by
      rw [← map_zero cls]
      exact congrArg cls (Subtype.ext (funext fun n => zero_smul ℂ (1 : A)))
    have e1 : cls (scal (fun _ => 1) (by simp) : BSeq A) = 1 := by
      rw [← map_one cls]
      exact congrArg cls (Subtype.ext (funext fun n => one_smul ℂ (1 : A)))
    rwa [e0, e1, zero_mul, one_mul, add_zero, heEc, hp₂c, S.GF] at h1
  obtain ⟨g₀, hg₀, hg₀G⟩ := hGE
  obtain ⟨g, hg1, hgg₀, hgt⟩ := exists_contraction hc1 (hg₀G.trans hcG.symm)
  have hgE : ∀ n, g.1 n ∈ SE n := fun n => by
    obtain ⟨t, ht⟩ := hgt n
    rw [ht]; exact cornerSet_smul (hg₀ n) t
  have hgG : cls g = G := hgg₀.trans hg₀G
  have hgG' : cls (adj g) = G := by
    rw [cls_adj (hgG.trans hcG.symm), ← hcG]
    exact congrArg cls (Subtype.ext (funext fun n => (hcs n).star_eq))
  have hhG : cls (adj g * g) = G * G := by rw [map_mul, hgG, hgG']
  have hmem : ∀ y ∈ X, cls (const (φ y)) ∈ Xq := fun y hy =>
    ⟨φ y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ hy), rfl⟩
  have GGz₁ : G * G * z₁ = G * G := by rw [mul_assoc, S.G₁]
  have z₁GG : z₁ * (G * G) = G * G := by rw [← mul_assoc, S.G₁']
  have GGz₂ : G * G * z₂ = z₂ := by rw [mul_assoc, S.G₂, S.G₂]
  have z₂GG : z₂ * (G * G) = z₂ := by rw [← mul_assoc, S.G₂', S.G₂']
  have PGG : P * (G * G) = G * G := by rw [← mul_assoc, hPG]
  have GGP : G * G * P = G * G := by rw [mul_assoc, hGP]
  have hXP : ∀ y ∈ X, P * cls (const (φ y)) = cls (const (φ y)) ∧
      cls (const (φ y)) * P = cls (const (φ y)) := fun y hy => by
    have := hXφ (φ y) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ hy))
    rw [hP, ← map_mul, ← map_mul]
    exact ⟨congrArg cls (Subtype.ext (funext fun _ => this.1)),
      congrArg cls (Subtype.ext (funext fun _ => this.2))⟩
  have ev1 : ∀ᶠ n in atTop, ∀ y ∈ X, ‖(adj g * g).1 n * φ y - φ y * (adj g * g).1 n‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro y hy
    refine cls_eq_iff.1 (?_ : cls (adj g * g * const (φ y)) = cls (const (φ y) * (adj g * g))) ε hε
    rw [map_mul, map_mul (cls) (const (φ y)), hhG]
    exact S.comm _ (hmem y hy)
  have ev2 : ∀ᶠ n in atTop, ∀ y ∈ X, ∃ c ∈ SC n, ‖(adj g * g).1 n * φ y - c‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro y hy
    refine eventually_exists (a := adj g * g * const (φ y)) ?_ hε
    rw [map_mul, hhG]
    refine mem_corner' huC1 (S.C_mem _ (hmem y hy)) ?_
    rw [heCc, ← mul_assoc, z₁GG, S.comm _ (hmem y hy), mul_assoc, GGz₁]
  have ev3 : ∀ᶠ n in atTop, ∀ y ∈ X, ∃ c ∈ SD n, ‖(φ 1 - (adj g * g).1 n) * φ y - c‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro y hy
    refine eventually_exists (a := (const (φ 1) - adj g * g) * const (φ y)) ?_ hε
    rw [map_mul, map_sub, hhG]
    refine mem_corner' huD1 (S.D_mem _ (hmem y hy)) ?_
    have e1 : (P - z₂) * (P - G * G) = P - G * G := by
      rw [sub_mul, mul_sub, mul_sub, hPP, PGG, hz₂P, z₂GG, sub_self, sub_zero]
    have e2 : (P - G * G) * (P - z₂) = P - G * G := by
      rw [sub_mul, mul_sub, mul_sub, hPP, hPz₂, GGP, GGz₂]; abel
    have e3 : (P - G * G) * cls (const (φ y)) = cls (const (φ y)) * (P - G * G) := by
      rw [sub_mul, mul_sub, (hXP y hy).1, (hXP y hy).2, S.comm _ (hmem y hy)]
    rw [heDc, ← mul_assoc, e1, e3, mul_assoc, e2]
  have ev4 : ∀ᶠ n in atTop, ∀ y ∈ X, ∃ c ∈ SE n,
      ‖(adj g * g).1 n * (φ 1 - (adj g * g).1 n) * φ y - c‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro y hy
    refine eventually_exists (a := adj g * g * (const (φ 1) - adj g * g) * const (φ y)) ?_ hε
    rw [map_mul, map_mul, map_sub, hhG]
    refine mem_corner' huE1 (S.E_mem _ (hmem y hy)) ?_
    have e1 : (z₁ - z₂) * (G * G * (P - G * G)) = G * G * (P - G * G) := by
      have : z₂ * (P - G * G) = 0 := by rw [mul_sub, hz₂P, z₂GG, sub_self]
      rw [← mul_assoc, sub_mul, z₁GG, z₂GG, sub_mul, this, sub_zero]
    have e2 : G * G * (P - G * G) * (z₁ - z₂) = G * G * (P - G * G) := by
      have h1 : (P - G * G) * z₂ = 0 := by rw [sub_mul, hPz₂, GGz₂, sub_self]
      have h2 : (P - G * G) * z₁ = z₁ - G * G := by rw [sub_mul, S.left₁, GGz₁]
      rw [mul_assoc, mul_sub _ z₁ z₂, h1, h2, sub_zero, mul_sub, mul_sub, GGz₁, GGP]
    have e3 : G * G * (P - G * G) * cls (const (φ y)) =
        cls (const (φ y)) * (G * G * (P - G * G)) := by
      have : (P - G * G) * cls (const (φ y)) = cls (const (φ y)) * (P - G * G) := by
        rw [sub_mul, mul_sub, (hXP y hy).1, (hXP y hy).2, S.comm _ (hmem y hy)]
      rw [mul_assoc, this, ← mul_assoc, S.comm _ (hmem y hy), mul_assoc]
    rw [heEc, ← mul_assoc, e1, e3, mul_assoc, e2]
  obtain ⟨n, bC, bD, v1, v2, v3, v4, rC, rD, rE⟩ := (ballC.and (ballD.and (ev1.and (ev2.and
    (ev3.and (ev4.and (relC.and (relD.and relE)))))))).exists
  have hCn := hCf n
  have hDn := hDf n
  have hEn := hEf n
  have z0 : IsStarProjection ((0 : BSeq A).1 n) := .zero A
  obtain ⟨TC, fC, -, hTC⟩ := exists_subalgebra φ hφ hr (C n) (r := (const (φ 1) - p₁).1 n)
    (s := (0 : BSeq A).1 n) (heC n) (heCm n) (huC n).1 (hq₁ n) z0 (mul_zero _)
    (by rw [rC]; change p₁.1 n * (φ 1 - p₁.1 n) = 0; rw [mul_sub, h10, h11, sub_self])
    (mul_zero _) (by rw [rC]; change p₁.1 n + (φ 1 - p₁.1 n) + 0 = φ 1; abel)
  obtain ⟨TD, fD, -, hTD⟩ := exists_subalgebra φ hφ hr (D n) (r := p₂.1 n)
    (s := (0 : BSeq A).1 n) (heD n) (heDm n) (huD n).1 (hp₂ n) z0 (mul_zero _)
    (by rw [rD]; change (φ 1 - p₂.1 n) * p₂.1 n = 0; rw [sub_mul, h02, h22, sub_self])
    (mul_zero _) (by rw [rD]; change φ 1 - p₂.1 n + p₂.1 n + 0 = φ 1; abel)
  obtain ⟨TE, fE, hTE', hTE⟩ := exists_subalgebra φ hφ hr (E n) (r := p₂.1 n)
    (s := (const (φ 1) - p₁).1 n) (heE n) (heEm n) (huE n).1 (hp₂ n) (hq₁ n) (ort n)
    (relE' n rE).1 (relE' n rE).2
    (by rw [rE]; change p₁.1 n - p₂.1 n + p₂.1 n + (φ 1 - p₁.1 n) = φ 1; abel)
  obtain ⟨k, hk, hkg⟩ := hTE _ (hgE n)
  have nφ : ∀ b : B, ‖b‖ = ‖φ b‖ := fun b => (NonUnitalStarAlgHom.norm_map φ hφ b).symm
  have hφh : φ (star k * k) = (adj g * g).1 n := by rw [map_mul, map_star, hkg]; rfl
  refine ⟨TC, TD, TE, star k * k, fC, fD, fE, mul_mem (star_mem hk) hk, ⟨k, rfl⟩, ?_, ?_, ?_⟩
  · have h1 : ‖k‖ ≤ 1 := by rw [nφ, hkg]; exact hg1 n
    exact norm_mul_le_one (by rwa [norm_star]) h1
  · intro y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [nφ, map_sub, map_mul, map_mul φ y, hφh]
      exact v1 y hy
    · obtain ⟨c, hc, h1⟩ := v2 y hy
      obtain ⟨b, hb, rfl⟩ := hTC c hc
      exact ⟨b, hb, by rw [nφ, map_sub, map_mul, hφh]; exact h1⟩
    · obtain ⟨c, hc, h1⟩ := v3 y hy
      obtain ⟨b, hb, rfl⟩ := hTD c hc
      exact ⟨b, hb, by rw [nφ, map_sub, map_mul, map_sub, hφh]; exact h1⟩
    · obtain ⟨c, hc, h1⟩ := v4 y hy
      obtain ⟨b, hb, rfl⟩ := hTE c hc
      exact ⟨b, hb, by rw [nφ, map_sub, map_mul, map_mul, map_sub, hφh]; exact h1⟩
  · intro e he he1
    have h1 : φ e ∈ SE' n := Or.inr ⟨rE, hTE' e he⟩
    rw [nφ] at he1
    constructor
    · obtain ⟨c, hc, h2⟩ := bC _ h1 he1
      obtain ⟨b, hb, rfl⟩ := hTC c hc
      exact ⟨b, hb, by rw [nφ, map_sub]; exact h2⟩
    · obtain ⟨c, hc, h2⟩ := bD _ h1 he1
      obtain ⟨b, hb, rfl⟩ := hTD c hc
      exact ⟨b, hb, by rw [nφ, map_sub]; exact h2⟩

end TruthMines.ComplexityRankCorners
