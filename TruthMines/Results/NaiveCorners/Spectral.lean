module

public import TruthMines.Results.NaiveCorners.Statement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two mixing estimates for the regular representation

We use the same irreducible decomposition for ordinary correlations and for
the mean square of the conjugacy average. On a minimal invariant space the
conjugacy average is scalar, so the latter estimate follows from the former.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.NaiveCorners
open Finset Module
open scoped BigOperators InnerProductSpace ComplexConjugate

variable {G : Type*} [Group G] [Fintype G]
local notation "E" => EuclideanSpace ℂ G

private def L (g : G) : E ≃ₗᵢ[ℂ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft g).symm

private lemma L_apply (g : G) (v : E) (x : G) : L g v x = v (g*x) := rfl
private lemma LL (g h : G) (v : E) : L g (L h v) = L (h*g) v := by
  ext x
  simp only [L_apply, mul_assoc]

private def Stable (W : Submodule ℂ E) : Prop := ∀ g : G, ∀ v ∈ W, L g v ∈ W

private def Minimal (W : Submodule ℂ E) : Prop :=
  ∀ U : Submodule ℂ E, U ≤ W → U ≠ ⊥ → Stable U → U = W

private def act {W : Submodule ℂ E} (s : Stable W) (g : G) : Module.End ℂ W :=
  (L g).toLinearEquiv.toLinearMap.restrict (s g)

private lemma act_act {W : Submodule ℂ E} (s : Stable W) (g h : G) (v : W) :
    act s g (act s h v) = act s (h*g) v := Subtype.ext (LL g h v)

private lemma act_inner {W : Submodule ℂ E} (s : Stable W) (g : G) (v w : W) :
    ⟪act s g v, act s g w⟫_ℂ = ⟪v, w⟫_ℂ :=
  (L g).inner_map_map (v : E) (w : E)

private lemma scalar {W : Submodule ℂ E} (hn : W ≠ ⊥) (s : Stable W) (m : Minimal W)
    (T : Module.End ℂ W) (ht : ∀ g v, T (act s g v) = act s g (T v)) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨c,hc⟩ := T.exists_eigenvalue
  let U := (T.eigenspace c).map W.subtype
  have hU : U ≤ W := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  have hne : U ≠ ⊥ := by
    obtain ⟨v,hv,h0⟩ := hc.exists_hasEigenvector
    exact U.ne_bot_iff.mpr ⟨v, ⟨v,hv,rfl⟩, fun h => h0 (Subtype.ext h)⟩
  have hu : Stable U := by
    rintro g _ ⟨v, hv, rfl⟩
    refine ⟨act s g v, Module.End.mem_eigenspace_iff.mpr ?_, rfl⟩
    rw [ht, Module.End.mem_eigenspace_iff.mp hv, map_smul]
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have h : (v : E) ∈ U := (m U hU hne hu).symm ▸ v.property
  obtain ⟨w, hw, hwv⟩ := h
  have e : w = v := Subtype.ext hwv
  subst w
  exact Module.End.mem_eigenspace_iff.mp hw

private lemma coeff_identity {W : Submodule ℂ E} (hn : W ≠ ⊥) (s : Stable W)
    (m : Minimal W) (v : W) :
    (↑(finrank ℂ W) : ℝ) * (𝔼 g : G, ‖⟪act s g v, v⟫_ℂ‖^2) = (‖v‖^2)^2 := by
  let T : Module.End ℂ W := ∑ h : G,
    (innerₛₗ ℂ (act s h v)).smulRight (act s h v)
  have app (w : W) : T w = ∑ h : G, ⟪act s h v, w⟫_ℂ • act s h v := by
    simp [T, LinearMap.sum_apply]
  have commute (g : G) (w : W) : T (act s g w) = act s g (T w) := by
    rw [app, app, map_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    rw [show Equiv.mulRight g h = h*g from rfl, ← act_act, act_inner, map_smul]
  obtain ⟨c,hc⟩ := scalar hn s m T commute
  have tr : c * (finrank ℂ W : ℂ) = (Fintype.card G : ℂ) * (‖v‖ : ℂ)^2 := by
    have := congrArg (LinearMap.trace ℂ W) hc.symm
    simp only [T, map_sum, LinearMap.trace_smulRight, innerₛₗ_apply_apply, act_inner] at this
    simpa [inner_self_eq_norm_sq_to_K] using this
  have iden : ((∑ h : G, ‖⟪act s h v,v⟫_ℂ‖^2 : ℝ) : ℂ) = c * (‖v‖ : ℂ)^2 := by
    calc
      _ = ⟪v, T v⟫_ℂ := by
        rw [app, inner_sum, Complex.ofReal_sum]
        refine sum_congr rfl fun h _ => ?_
        symm
        refine (inner_smul_right v (act s h v) ⟪act s h v, v⟫_ℂ).trans ?_
        rw [← inner_conj_symm v (act s h v), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = _ := by rw [hc]; simp [inner_smul_right, inner_self_eq_norm_sq_to_K]
  rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, div_eq_iff (by positivity)]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, iden, Complex.ofReal_pow]
  linear_combination (‖v‖ : ℂ)^2 * tr

private def C (h : G) (v : E) : E :=
  (Fintype.card G : ℂ)⁻¹ • ∑ a : G, L (a*h*a⁻¹) v

private lemma c_inner (h : G) (v : E) :
    ⟪v, C h v⟫_ℂ = 𝔼 a : G, ⟪v, L (a*h*a⁻¹) v⟫_ℂ := by
  rw [C, Fintype.expect_eq_sum_div_card, inner_smul_right, inner_sum, div_eq_inv_mul]

private lemma c_scalar {W : Submodule ℂ E} (hn : W ≠ ⊥) (s : Stable W)
    (m : Minimal W) (h : G) (v : E) (hv : v ∈ W) : ∃ c : ℂ, C h v = c • v := by
  let T : Module.End ℂ W := ∑ a : G, act s (a*h*a⁻¹)
  have ht (g : G) (w : W) : T (act s g w) = act s g (T w) := by
    simp only [T, LinearMap.sum_apply, map_sum, act_act]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => ?_
    rw [show Equiv.mulLeft g a = g*a from rfl, show g*(a*h*a⁻¹) = g*a*h*(g*a)⁻¹*g by group]
  obtain ⟨c,hc⟩ := scalar hn s m T ht
  have he : T ⟨v,hv⟩ = c • (⟨v,hv⟩ : W) := by rw [hc]; rfl
  change (∑ a : G, act s (a*h*a⁻¹)) _ = _ at he
  rw [LinearMap.sum_apply] at he
  have hi := congrArg W.subtype he
  rw [map_sum, map_smul] at hi
  change ∑ a : G, L (a*h*a⁻¹) v = c • v at hi
  exact ⟨_, by rw [C,hi,smul_smul]⟩

private lemma coeff_class (h : G) (v : E) (hc : ∃ c : ℂ, C h v = c • v) :
    ‖C h v‖^2 * ‖v‖^2 ≤ 𝔼 a : G, ‖⟪L (a*h*a⁻¹) v,v⟫_ℂ‖^2 := by
  have eq : ‖C h v‖^2 * ‖v‖^2 = ‖⟪v,C h v⟫_ℂ‖^2 := by
    obtain ⟨c,he⟩ := hc
    rw [he, norm_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg v)]
    ring
  rw [eq, c_inner]
  let f (a : G) := ⟪v,L (a*h*a⁻¹) v⟫_ℂ
  have h1 : ‖𝔼 a : G, f a‖ ≤ 𝔼 a : G, ‖f a‖ := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
      Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  have h2 := expect_mul_sq_le_sq_mul_sq univ (fun _ : G => (1:ℝ)) (fun a => ‖f a‖)
  simpa only [one_mul, one_pow, Fintype.expect_const, f, norm_inner_symm v] using h2

private def Bounds (d : ℝ) (v : E) : Prop :=
  d * (𝔼 h, ‖⟪L h v,v⟫_ℂ‖^2) ≤ (‖v‖^2)^2 ∧
  d * (𝔼 h, ‖C h v‖^2) ≤ ‖v‖^2

private lemma minimal_bounds {W : Submodule ℂ E} (hn : W ≠ ⊥) (s : Stable W)
    (m : Minimal W) (v : E) (hv : v ∈ W) (d : ℝ) (hd : 0 ≤ d)
    (dw : d ≤ finrank ℂ W) : Bounds d v := by
  have first : d * (𝔼 h, ‖⟪L h v,v⟫_ℂ‖^2) ≤ (‖v‖^2)^2 :=
    (mul_le_mul_of_nonneg_right dw (by positivity)).trans_eq (coeff_identity hn s m ⟨v,hv⟩)
  refine ⟨first, ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0,C]
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hv0) 2)
  rw [mul_assoc, expect_mul, ← sq]
  refine le_trans (mul_le_mul_of_nonneg_left (expect_le_expect fun h _ =>
    coeff_class h v (c_scalar hn s m h v hv)) hd) ?_
  rw [expect_comm]
  refine (mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun a _ => ?_) hd).trans first
  exact le_of_eq (Fintype.expect_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight a⁻¹))
    _ _ fun _ => rfl)

private lemma add_bounds {u v : E} {d : ℝ} (hd : 0 ≤ d) (hu : Bounds d u)
    (hv : Bounds d v) (ho : ∀ a b, ⟪L a u,L b v⟫_ℂ = 0) : Bounds d (u+v) := by
  have h1 (w : E) : L (1:G) w = w := by ext; simp [L_apply]
  have orth : ⟪u,v⟫_ℂ = 0 := by simpa [h1] using ho 1 1
  have P (x y : E) (o : ⟪x,y⟫_ℂ = 0) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y o
  constructor
  · let f (h : G) := ‖⟪L h u,u⟫_ℂ‖
    let j (h : G) := ‖⟪L h v,v⟫_ℂ‖
    have cross : d * (𝔼 h, f h * j h) ≤ ‖u‖^2 * ‖v‖^2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq d]
      have h := mul_le_mul_of_nonneg_left (expect_mul_sq_le_sq_mul_sq univ f j)
        (sq_nonneg d)
      rw [sq d, mul_mul_mul_comm d] at h
      exact h.trans (mul_le_mul hu.1 hv.1 (by positivity) (by positivity))
    have top (h : G) : ‖⟪L h (u+v),u+v⟫_ℂ‖^2 ≤
        f h^2 + j h^2 + 2 * (f h * j h) := by
      have e : ⟪L h u,v⟫_ℂ = 0 := by simpa [h1] using ho h 1
      have e' : ⟪L h v,u⟫_ℂ = 0 := by
        rw [← inner_conj_symm]; simp [show ⟪u,L h v⟫_ℂ = 0 by simpa [h1] using ho 1 h]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,e,e', add_zero,zero_add]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      dsimp [f,j]
      exact le_of_eq (by ring)
    refine (mul_le_mul_of_nonneg_left (expect_le_expect fun h _ => top h) hd).trans ?_
    rw [expect_add_distrib, expect_add_distrib, ← mul_expect, P u v orth]
    dsimp [f,j] at *
    nlinarith only [cross, hu.1, hv.1]
  · have eq (h : G) : ‖C h (u+v)‖^2 = ‖C h u‖^2 + ‖C h v‖^2 := by
      have e : C h (u+v) = C h u + C h v := by simp [C, map_add,sum_add_distrib,smul_add]
      rw [e]
      apply P
      simp only [C, inner_smul_left, inner_smul_right, sum_inner, inner_sum, ho,
        sum_const_zero, mul_zero]
    simp_rw [eq]
    rw [expect_add_distrib, mul_add, P u v orth]
    exact add_le_add hu.2 hv.2

private lemma all_bounds {D : ℕ} (q : Quasirandom G D)
    (W : Submodule ℂ E) (s : Stable W) (z : ∀ v ∈ W, ∑ x, v x = 0)
    (v : E) (hv : v ∈ W) : Bounds D v := by
  classical
  induction en : finrank ℂ W using Nat.strong_induction_on generalizing W v with
  | h n ih =>
    by_cases hn : W = ⊥
    · have h : v = 0 := by simpa [hn] using hv
      simp [h, Bounds, C]
    by_cases m : Minimal W
    · exact minimal_bounds hn s m v hv D (by positivity) (by exact_mod_cast q W hn z s)
    unfold Minimal at m
    push Not at m
    obtain ⟨U, us, un, su, une⟩ := m
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := U) v
    have yw : y ∈ W := by simpa using W.sub_mem hv (us hx)
    have so : Stable (W ⊓ Uᗮ) := by
      intro g w hw
      refine ⟨s g w hw.1,(U.mem_orthogonal _).mpr fun t ht => ?_⟩
      have h := (U.mem_orthogonal _).mp hw.2 _ (su g⁻¹ t ht)
      rw [← (L g).inner_map_map] at h
      simpa only [LL, inv_mul_cancel, show L (1:G) t = t by ext; simp [L_apply]] using h
    have lt : W ⊓ Uᗮ < W := by
      refine lt_of_le_of_ne inf_le_left fun e => un (eq_bot_iff.mpr fun t ht => ?_)
      have ht' : t ∈ W ⊓ Uᗮ := e.symm ▸ us ht
      exact inner_self_eq_zero.mp ((U.mem_orthogonal _).mp ht'.2 t ht)
    refine add_bounds (by positivity)
      (ih _ (en ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne us une))
        U su (fun t ht => z t (us ht)) x hx rfl)
      (ih _ (en ▸ Submodule.finrank_lt_finrank_of_lt lt)
        _ so (fun t ht => z t ht.1) y ⟨yw,hy⟩ rfl) ?_
    intro a b
    exact (U.mem_orthogonal _).mp (so b y ⟨yw,hy⟩).2 _ (su a x hx)

private def vec (f : G → ℝ) : E := WithLp.toLp 2 fun x => (f x : ℂ)

omit [Group G] in
private lemma vec_norm (f : G → ℝ) : ‖vec f‖^2 = ∑ x, f x ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
    PiLp.inner_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum]
  simp [vec]
  exact sum_congr rfl fun i _ => by rw [← Complex.ofReal_pow,sq_abs,Complex.ofReal_pow]

private lemma vec_bounds {D : ℕ} (q : Quasirandom G D) (f : G → ℝ) (hf : 𝔼 x, f x = 0) :
    Bounds D (vec f) := by
  let W : Submodule ℂ E := {
    carrier := {v | ∑ x, v x = 0}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change ∑ x, (a x + b x) = 0
      rw [sum_add_distrib, show ∑ x, a x = 0 from ha, show ∑ x, b x = 0 from hb, add_zero]
    smul_mem' := by
      intro c a ha
      change ∑ x, c * a x = 0
      rw [← mul_sum, show ∑ x, a x = 0 from ha, mul_zero] }
  refine all_bounds q W ?_ (fun _ h => h) _ ?_
  · intro g w hw
    exact (Equiv.sum_comp (Equiv.mulLeft g) (fun x => w x)).trans (show ∑ x, w x = 0 from hw)
  · rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hf
    have e := hf.resolve_right (by positivity)
    change ∑ x, (f x : ℂ) = 0
    rw [← Complex.ofReal_sum,e,Complex.ofReal_zero]

variable {D : ℕ}

/-- Mean-square mixing along ordinary left translates. -/
theorem corr_mix (q : Quasirandom G D) (pos : 0 < D) (f : G → ℝ)
    (hf : 𝔼 x, f x = 0) (bf : ∀ x, |f x| ≤ 1) :
    (𝔼 h, (𝔼 x, f (h*x) * f x)^2) ≤ 1 / D := by
  have he (h : G) : ‖⟪L h (vec f), vec f⟫_ℂ‖^2 = (∑ x, f (h*x) * f x)^2 := by
    have hi : ⟪L h (vec f), vec f⟫_ℂ = ((∑ x, f (h*x)*f x : ℝ) : ℂ) := by
      rw [PiLp.inner_apply, Complex.ofReal_sum]
      simp [vec,L,LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft',RCLike.inner_apply,mul_comm]
    rw [hi, Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h := (vec_bounds q f hf).1
  simp_rw [he,vec_norm] at h
  have e : (∑ x, f x ^ 2) ≤ (Fintype.card G : ℝ) := by
    simpa using sum_le_sum (s := univ) (fun x _ => show f x^2 ≤ 1 by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (bf x) 2)
  have he' (h : G) : (𝔼 x, f (h*x) * f x)^2 =
      (∑ x, f (h*x)*f x)^2 / (Fintype.card G : ℝ)^2 := by
    rw [Fintype.expect_eq_sum_div_card,div_pow]
  simp_rw [he']
  rw [← expect_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (D:ℝ),one_mul]
  exact h.trans (pow_le_pow_left₀ (by positivity) e _)

private lemma conj_mix_zero (q : Quasirandom G D) (pos : 0 < D) (f : G → ℝ)
    (hf : 𝔼 x, f x = 0) :
    (𝔼 h : G, 𝔼 x, (𝔼 a : G, f (a*h*a⁻¹*x))^2) ≤ (𝔼 x, f x^2) / D := by
  have he (h : G) : C h (vec f) = vec (fun x => 𝔼 a : G, f (a*h*a⁻¹*x)) := by
    ext x
    simp only [C, PiLp.smul_apply, WithLp.ofLp_sum,Finset.sum_apply, smul_eq_mul, L_apply]
    change _ = ((𝔼 a : G, f (a*h*a⁻¹*x) : ℝ) : ℂ)
    rw [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_sum,div_eq_inv_mul]
    rfl
  have h := (vec_bounds q f hf).2
  simp_rw [he,vec_norm] at h
  simp_rw [Fintype.expect_eq_sum_div_card (fun x => f x ^ 2),
    show ∀ h : G, (𝔼 x, (𝔼 a : G, f (a*h*a⁻¹*x))^2) =
      (∑ x, (𝔼 a : G, f (a*h*a⁻¹*x))^2) / Fintype.card G from
      fun _ => Fintype.expect_eq_sum_div_card _]
  rw [← expect_div, div_right_comm _ (Fintype.card G : ℝ) (D : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rwa [le_div_iff₀ (by positivity), mul_comm]

/-- Class averaging has small mean square apart from the constant component. -/
theorem conj_mix (q : Quasirandom G D) (pos : 0 < D) (f : G → ℝ) (bf : ∀ x, |f x| ≤ 1) :
    (𝔼 h : G, 𝔼 x, (𝔼 a : G, f (a*h*a⁻¹*x))^2) ≤ (𝔼 x, f x)^2 + 1 / D := by
  let m := 𝔼 x, f x
  let j := fun x => f x - m
  have hj : 𝔼 x, j x = 0 := by simp [j,expect_sub_distrib,m]
  have e : (𝔼 x, j x^2) ≤ 1 := by
    have b : (𝔼 x, f x^2) ≤ 1 := expect_le univ_nonempty fun x _ => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (bf x) 2
    have eq (x) : j x^2 = f x^2 - 2*m*f x + m^2 := by unfold j; ring
    simp_rw [eq]
    rw [expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const]
    unfold m
    nlinarith
  have e' (h : G) : (𝔼 x, (𝔼 a : G, f (a*h*a⁻¹*x))^2) =
      m^2 + 𝔼 x, (𝔼 a : G, j (a*h*a⁻¹*x))^2 := by
    have aux (x) : (𝔼 a : G, f (a*h*a⁻¹*x))^2 =
        (𝔼 a : G, j (a*h*a⁻¹*x))^2 + 2*m*(𝔼 a : G, j (a*h*a⁻¹*x)) + m^2 := by
      simp only [j, expect_sub_distrib,Fintype.expect_const]
      ring
    have h0 : (𝔼 x, 𝔼 a : G, j (a*h*a⁻¹*x)) = 0 := by
      rw [expect_comm]
      trans 𝔼 _ : G, 𝔼 x, j x
      · exact expect_congr rfl fun a _ => Fintype.expect_equiv (Equiv.mulLeft (a*h*a⁻¹)) _ _ (fun _ => rfl)
      · rw [hj,Fintype.expect_const]
    simp_rw [aux]
    rw [expect_add_distrib,expect_add_distrib,← mul_expect,h0,Fintype.expect_const]
    ring
  simp_rw [e']
  rw [expect_add_distrib,Fintype.expect_const]
  exact add_le_add le_rfl ((conj_mix_zero q pos j hj).trans
    (div_le_div_of_nonneg_right e (by positivity)))

end TruthMines.Results.NaiveCorners
