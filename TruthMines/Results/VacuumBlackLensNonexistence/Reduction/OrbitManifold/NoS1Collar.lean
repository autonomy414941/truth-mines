module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.OrbitQuotientBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Winding-Number Obstruction to `S¹` Boundary Collars on `BAll S` (Seam C1)

Proves `no_s1_boundary_collar`: the full orbit space `BAll S` (whose regular interior `BReg S`
is simply connected and contains the asymptotically flat end strip) cannot contain an embedded
open-in-`BAll S` boundary collar `H : [0, 1] × (ℝ / ℤ) → BAll S` mapping `{0} × (ℝ / ℤ)`
outside `inclIntToAll S '' BRegSet S`, `(0, 1] × (ℝ / ℤ)` into `inclIntToAll S '' BRegSet S`,
and smoothly immersing a neighborhood of `(1/2, 0)` into a regular slice chart.

Used both in `HorizonMeridian.lean` (ruling out a pole-free `T³` horizon with `B_H ≃ S¹`) and
in `BoundaryAndRods.lean` (ruling out closed `S¹` open-axis loops in `S.SliceInt`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Filter Matrix Set Topology
open scoped Classical ContDiff Manifold

open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction
open TruthMines.Results.WeylBlackLens

noncomputable section

/-! ## Section 1: Continuous Angle Lifts & Box-Homotopy Winding Calculus on `[0, 1]` -/

section WindingCalculus

/-- If two unit-norm complex numbers satisfy `‖z - w‖ < 1`, then `z * star w ∈ Complex.slitPlane`. -/
private theorem mul_star_mem_slitPlane_of_norm_sub_lt_one {z w : ℂ}
    (hw : ‖w‖ = 1) (hlt : ‖z - w‖ < 1) :
    z * star w ∈ Complex.slitPlane := by
  have hdist : ‖z * star w - 1‖ < 1 := by
    have hmul : z * star w - 1 = (z - w) * star w := by
      have hw1 : w * star w = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', hw]; simp
      calc z * star w - 1 = z * star w - w * star w := by rw [hw1]
        _ = (z - w) * star w := by ring
    rw [hmul, norm_mul, norm_star, hw, mul_one]
    exact hlt
  have hre_le : 1 - (z * star w).re ≤ ‖z * star w - 1‖ := by
    have h1 : 1 - (z * star w).re = (1 - z * star w).re := by simp
    calc 1 - (z * star w).re = (1 - z * star w).re := h1
      _ ≤ ‖1 - z * star w‖ := Complex.re_le_norm _
      _ = ‖z * star w - 1‖ := norm_sub_rev _ _
  rw [Complex.mem_slitPlane_iff]
  exact Or.inl (by linarith)

/-- For unit-norm `z, w : ℂ`, `exp (arg (z * star w) * I) * w = z`. -/
private theorem exp_arg_mul_star_mul {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Complex.exp ((Complex.arg (z * star w) : ℂ) * Complex.I) * w = z := by
  have hnorm : ‖z * star w‖ = 1 := by rw [norm_mul, norm_star, hz, hw, mul_one]
  have hdecomp := Complex.norm_mul_exp_arg_mul_I (z * star w)
  rw [hnorm, Complex.ofReal_one, one_mul] at hdecomp
  rw [hdecomp, mul_assoc]
  have hww : star w * w = 1 := by rw [Complex.star_def, Complex.conj_mul', hw]; simp
  rw [hww, mul_one]

/-- Every continuous unit-norm map `f : [0, 1] → S¹ ⊂ ℂ` admits a continuous real angle lift
`θ : [0, 1] → ℝ` with `f t = exp (θ t * I)`. -/
theorem exists_unitInterval_angle_lift {f : unitInterval → ℂ}
    (hf_cont : Continuous f) (hf_norm : ∀ t, ‖f t‖ = 1) :
    ∃ θ : unitInterval → ℝ, Continuous θ ∧
      ∀ t, f t = Complex.exp ((θ t : ℂ) * Complex.I) := by
  have hf_unif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_unif 1 one_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hstep_lt : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_trans hN₀ (by dsimp only [N]; push_cast; linarith)
    rwa [div_lt_iff₀ hN_r, mul_comm, ← div_lt_iff₀ hδ_pos]
  let pt : ∀ k : ℕ, k ≤ N → unitInterval := fun k hk => gridPt N hN_pos k hk
  -- Inductive angle lift on `[0, k/N]` for `0 ≤ k ≤ N`.
  suffices hind : ∀ k : ℕ, k ≤ N →
      ∃ θ : unitInterval → ℝ,
        ContinuousOn θ {t : unitInterval | (t : ℝ) ≤ (k : ℝ) / N} ∧
        ∀ t : unitInterval, (t : ℝ) ≤ (k : ℝ) / N →
          f t = Complex.exp ((θ t : ℂ) * Complex.I) by
    obtain ⟨θ, hθ_cont, hθ_lift⟩ := hind N le_rfl
    have huniv : {t : unitInterval | (t : ℝ) ≤ (N : ℝ) / N} = Set.univ := by
      ext t; simp [t.2.2]
    rw [huniv, continuousOn_univ] at hθ_cont
    exact ⟨θ, hθ_cont, fun t => hθ_lift t (by rw [div_self hN_r.ne']; exact t.2.2)⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => Complex.arg (f 0), continuousOn_const, fun t ht => ?_⟩
    have ht0 : t = 0 := by
      ext; exact le_antisymm (by simpa using ht) t.2.1
    rw [ht0]
    have hd := Complex.norm_mul_exp_arg_mul_I (f 0)
    rw [hf_norm 0, Complex.ofReal_one, one_mul] at hd
    exact hd.symm
  | succ k ih =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    obtain ⟨θ₀, hθ₀_cont, hθ₀_lift⟩ := ih hk'
    let p_k : unitInterval := pt k hk'
    have hp_k_val : (p_k : ℝ) = (k : ℝ) / N := rfl
    let A : Set unitInterval := {t : unitInterval | (t : ℝ) ≤ (k : ℝ) / N}
    let B : Set unitInterval :=
      {t : unitInterval | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N}
    have hA_closed : IsClosed A := isClosed_le continuous_subtype_val continuous_const
    have hB_closed : IsClosed B :=
      (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
    let θ_seg : unitInterval → ℝ := fun t =>
      θ₀ p_k + Complex.arg (f t * star (f p_k))
    have hB_slit : ∀ t ∈ B, f t * star (f p_k) ∈ Complex.slitPlane := fun t ht => by
      have hd : dist t p_k < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, hp_k_val]
        have hdiff_nn : 0 ≤ (t : ℝ) - (k : ℝ) / N := sub_nonneg.mpr ht.1
        have hdiff_le : (t : ℝ) - (k : ℝ) / N ≤ 1 / (N : ℝ) := by
          have h1 : ((k + 1 : ℕ) : ℝ) / N = (k : ℝ) / N + 1 / N := by push_cast; ring
          linarith [ht.2]
        rw [abs_of_nonneg hdiff_nn]
        exact lt_of_le_of_lt hdiff_le hstep_lt
      exact mul_star_mem_slitPlane_of_norm_sub_lt_one (hf_norm p_k) (by simpa [dist_eq_norm] using hδ hd)
    have hθ_seg_cont : ContinuousOn θ_seg B := by
      intro t ht
      have hmul : ContinuousAt (fun s => f s * star (f p_k)) t :=
        hf_cont.continuousAt.mul continuousAt_const
      have harg : ContinuousAt (fun s => Complex.arg (f s * star (f p_k))) t :=
        ContinuousAt.comp (g := Complex.arg) (f := fun s => f s * star (f p_k))
          (Complex.continuousAt_arg (hB_slit t ht)) hmul
      exact (continuousAt_const.add harg).continuousWithinAt
    have hθ_seg_lift : ∀ t ∈ B, f t = Complex.exp ((θ_seg t : ℂ) * Complex.I) := fun t _ => by
      dsimp only [θ_seg]
      push_cast
      rw [add_mul, Complex.exp_add, ← hθ₀_lift p_k (le_of_eq hp_k_val), mul_comm]
      exact (exp_arg_mul_star_mul (hf_norm t) (hf_norm p_k)).symm
    have hAB_agree : ∀ t ∈ A ∩ B, θ₀ t = θ_seg t := fun t ⟨htA, htB⟩ => by
      have hteq : t = p_k := Subtype.ext (le_antisymm htA htB.1)
      rw [hteq]
      dsimp only [θ_seg]
      have h1 : f p_k * star (f p_k) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', hf_norm p_k]; simp
      rw [h1, Complex.arg_one, add_zero]
    let θ_new : unitInterval → ℝ := fun t => if (t : ℝ) ≤ (k : ℝ) / N then θ₀ t else θ_seg t
    have hAB_union : A ∪ B = {t : unitInterval | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} := by
      ext t; simp only [Set.mem_union, Set.mem_ofPred_eq, A, B]
      constructor
      · rintro (h | h)
        · have : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
            div_le_div_of_nonneg_right (by push_cast; linarith) hN_r.le
          linarith
        · exact h.2
      · intro h
        by_cases hk_le : (t : ℝ) ≤ (k : ℝ) / N
        · exact Or.inl hk_le
        · exact Or.inr ⟨le_of_not_ge hk_le, h⟩
    have hθ_new_cont : ContinuousOn θ_new (A ∪ B) := by
      have h1 : ContinuousOn θ_new A :=
        hθ₀_cont.congr (fun t ht => by
          have ht' : (t : ℝ) ≤ (k : ℝ) / N := ht
          dsimp only [θ_new]; simp only [ht', ↓reduceIte])
      have h2 : ContinuousOn θ_new B :=
        hθ_seg_cont.congr (fun t ht => by
          dsimp only [θ_new]
          split_ifs with hA
          · exact hAB_agree t ⟨hA, ht⟩
          · rfl)
      exact h1.union_of_isClosed h2 hA_closed hB_closed
    rw [hAB_union] at hθ_new_cont
    refine ⟨θ_new, hθ_new_cont, fun t ht => ?_⟩
    dsimp only [θ_new]
    split_ifs with hA
    · exact hθ₀_lift t hA
    · exact hθ_seg_lift t ⟨le_of_not_ge hA, ht⟩

/-- Two continuous real angle lifts of the same `S¹`-valued curve on `[0, 1]` differ by a
constant integer multiple of `2π`, hence have identical net angle change `θ 1 - θ 0`. -/
theorem angle_lift_change_eq {θ₁ θ₂ : unitInterval → ℝ}
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (heq : ∀ t, Complex.exp ((θ₁ t : ℂ) * Complex.I) = Complex.exp ((θ₂ t : ℂ) * Complex.I)) :
    θ₁ 1 - θ₁ 0 = θ₂ 1 - θ₂ 0 := by
  let d : unitInterval → ℝ := fun t => (θ₁ t - θ₂ t) / (2 * Real.pi)
  have hd_cont : Continuous d := (hθ₁.sub hθ₂).div_const _
  have hd_int : ∀ t : unitInterval, ∃ n : ℤ, d t = (n : ℝ) := fun t => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (heq t)
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * ↑Real.pi := by push_cast; rfl
    rw [← h2pi] at hn
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_mul, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im] at him
    refine ⟨n, ?_⟩
    dsimp only [d]
    rw [div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    linarith
  have hd_eq : d 1 = d 0 := by
    by_contra hne
    have hconn : IsConnected (Set.range d) := isConnected_range hd_cont
    obtain ⟨n0, hn0⟩ := hd_int 0
    obtain ⟨n1, hn1⟩ := hd_int 1
    have hmid_mem : ∃ x ∈ Set.range d, ∀ n : ℤ, x ≠ (n : ℝ) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hn_lt : n0 > n1 := by
          have : (n1 : ℝ) < (n0 : ℝ) := by linarith
          exact_mod_cast this
        have hmem : (n1 : ℝ) + 1 / 2 ∈ Set.Icc (d 1) (d 0) := by
          rw [hn0, hn1]; constructor <;> linarith [show (n1 : ℝ) + 1 ≤ (n0 : ℝ) by exact_mod_cast hn_lt]
        refine ⟨(n1 : ℝ) + 1 / 2, hconn.isPreconnected.Icc_subset ⟨1, rfl⟩ ⟨0, rfl⟩ hmem, fun n heq' => ?_⟩
        have h2 : (2 * n1 + 1 : ℤ) = 2 * n := by
          have : (2 : ℝ) * ((n1 : ℝ) + 1 / 2) = 2 * (n : ℝ) := by linarith
          have : ((2 * n1 + 1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · have hn_lt : n0 < n1 := by
          have : (n0 : ℝ) < (n1 : ℝ) := by linarith
          exact_mod_cast this
        have hmem : (n0 : ℝ) + 1 / 2 ∈ Set.Icc (d 0) (d 1) := by
          rw [hn0, hn1]; constructor <;> linarith [show (n0 : ℝ) + 1 ≤ (n1 : ℝ) by exact_mod_cast hn_lt]
        refine ⟨(n0 : ℝ) + 1 / 2, hconn.isPreconnected.Icc_subset ⟨0, rfl⟩ ⟨1, rfl⟩ hmem, fun n heq' => ?_⟩
        have h2 : (2 * n0 + 1 : ℤ) = 2 * n := by
          have : ((2 * n0 + 1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    obtain ⟨x, ⟨t, rfl⟩, hx⟩ := hmid_mem
    obtain ⟨n, hn⟩ := hd_int t
    exact hx n hn
  have hdiff : θ₁ 1 - θ₂ 1 = θ₁ 0 - θ₂ 0 := by
    have hmul := congrArg (· * (2 * Real.pi)) hd_eq
    dsimp only [d] at hmul
    rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hmul
    exact hmul
  linarith

/-- Two continuous closed `S¹`-valued loops at pointwise distance `< 1` have the same winding
change. -/
theorem winding_eq_of_norm_sub_lt_one {f g : unitInterval → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_norm : ∀ t, ‖f t‖ = 1) (hg_norm : ∀ t, ‖g t‖ = 1)
    (hf_loop : f 1 = f 0) (hg_loop : g 1 = g 0)
    (hclose : ∀ t, ‖f t - g t‖ < 1)
    {θf θg : unitInterval → ℝ} (hθf : Continuous θf) (hθg : Continuous θg)
    (hf_lift : ∀ t, f t = Complex.exp ((θf t : ℂ) * Complex.I))
    (hg_lift : ∀ t, g t = Complex.exp ((θg t : ℂ) * Complex.I)) :
    θf 1 - θf 0 = θg 1 - θg 0 := by
  let h : unitInterval → ℝ := fun t => Complex.arg (f t * star (g t))
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro t
    have hmul : ContinuousAt (fun s => f s * star (g s)) t :=
      hf_cont.continuousAt.mul (continuous_star.continuousAt.comp hg_cont.continuousAt)
    have hslit : f t * star (g t) ∈ Complex.slitPlane :=
      mul_star_mem_slitPlane_of_norm_sub_lt_one (hg_norm t) (hclose t)
    exact ContinuousAt.comp (g := Complex.arg) (f := fun s => f s * star (g s))
      (Complex.continuousAt_arg hslit) hmul
  have hh_loop : h 1 = h 0 := by dsimp only [h]; rw [hf_loop, hg_loop]
  have heq : ∀ t, Complex.exp ((θf t : ℂ) * Complex.I) =
      Complex.exp (((θg t + h t : ℝ) : ℂ) * Complex.I) := fun t => by
    push_cast
    rw [add_mul, Complex.exp_add, ← hf_lift t, ← hg_lift t, mul_comm]
    exact (exp_arg_mul_star_mul (hf_norm t) (hg_norm t)).symm
  have hchg := angle_lift_change_eq hθf (hθg.add hh_cont) heq
  simp only [Pi.add_apply] at hchg
  linarith

/-- **Box-homotopy winding conservation**: for any continuous unit-norm map
`F : [0, 1] × [0, 1] → S¹ ⊂ ℂ`, the signed sum of net angle changes around the four edges of
the unit square vanishes:
`(Δθ_bottom) + (Δθ_right) - (Δθ_top) - (Δθ_left) = 0`. -/
theorem winding_zero_of_box_homotopy {F : unitInterval × unitInterval → ℂ}
    (hF_cont : Continuous F) (hF_norm : ∀ p, ‖F p‖ = 1)
    {θB θR θT θL : unitInterval → ℝ}
    (hθB : Continuous θB) (hθR : Continuous θR) (hθT : Continuous θT) (hθL : Continuous θL)
    (hB : ∀ s : unitInterval, F (0, s) = Complex.exp ((θB s : ℂ) * Complex.I))
    (hR : ∀ r : unitInterval, F (r, 1) = Complex.exp ((θR r : ℂ) * Complex.I))
    (hT : ∀ s : unitInterval, F (1, s) = Complex.exp ((θT s : ℂ) * Complex.I))
    (hL : ∀ r : unitInterval, F (r, 0) = Complex.exp ((θL r : ℂ) * Complex.I)) :
    (θB 1 - θB 0) + (θR 1 - θR 0) - (θT 1 - θT 0) - (θL 1 - θL 0) = 0 := by
  let p00 : unitInterval × unitInterval := (0, 0)
  let p01 : unitInterval × unitInterval := (0, 1)
  let p11 : unitInterval × unitInterval := (1, 1)
  let p10 : unitInterval × unitInterval := (1, 0)
  let eB : Path p00 p01 :=
    { toFun := fun s => (0, s)
      continuous_toFun := continuous_const.prodMk continuous_id
      source' := rfl, target' := rfl }
  let eR : Path p01 p11 :=
    { toFun := fun r => (r, 1)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl, target' := rfl }
  let eT : Path p10 p11 :=
    { toFun := fun s => (1, s)
      continuous_toFun := continuous_const.prodMk continuous_id
      source' := rfl, target' := rfl }
  let eL : Path p00 p10 :=
    { toFun := fun r => (r, 0)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl, target' := rfl }
  let γ : Path p00 p00 := (eB.trans eR).trans (eT.symm.trans eL.symm)
  -- Straight-line contraction of `γ` to `Path.refl (0, 0)` inside `[0, 1] × [0, 1]`.
  have hγ_null : Path.Homotopic γ (Path.refl p00) := by
    refine ⟨{
      toFun := fun p =>
        (⟨(1 - (p.1 : ℝ)) * ((γ p.2).1 : ℝ),
            ⟨mul_nonneg (sub_nonneg.mpr p.1.2.2) (γ p.2).1.2.1,
             by nlinarith [p.1.2.1, p.1.2.2, (γ p.2).1.2.1, (γ p.2).1.2.2]⟩⟩,
         ⟨(1 - (p.1 : ℝ)) * ((γ p.2).2 : ℝ),
            ⟨mul_nonneg (sub_nonneg.mpr p.1.2.2) (γ p.2).2.2.1,
             by nlinarith [p.1.2.1, p.1.2.2, (γ p.2).2.2.1, (γ p.2).2.2.2]⟩⟩)
      continuous_toFun := by
        have h1 : Continuous (fun p : unitInterval × unitInterval => 1 - (p.1 : ℝ)) :=
          continuous_const.sub (continuous_subtype_val.comp continuous_fst)
        have h2 : Continuous (fun p : unitInterval × unitInterval => ((γ p.2).1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_snd))
        have h3 : Continuous (fun p : unitInterval × unitInterval => ((γ p.2).2 : ℝ)) :=
          continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_snd))
        exact (h1.mul h2).subtype_mk _ |>.prodMk ((h1.mul h3).subtype_mk _)
      map_zero_left := fun s => by ext <;> simp
      map_one_left := fun s => by ext <;> simp [p00]
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · ext <;> simp [p00]
        · ext <;> simp [p00] }⟩
  obtain ⟨θγ, hθγ_cont, hθγ_lift⟩ :=
    exists_unitInterval_angle_lift (hF_cont.comp γ.continuous) (fun t => hF_norm (γ t))
  have hθγ_zero : θγ 1 = θγ 0 :=
    s1_winding_zero_of_nullhomotopic F hF_cont hF_norm hγ_null θγ hθγ_cont hθγ_lift
  -- Compare `θγ` on the 4 quarters `[0, 1/4]`, `[1/4, 1/2]`, `[1/2, 3/4]`, `[3/4, 1]`.
  let s0 : unitInterval → unitInterval := fun s =>
    ⟨(s : ℝ) / 4, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  let s1 : unitInterval → unitInterval := fun s =>
    ⟨1 / 4 + (s : ℝ) / 4, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  let s2 : unitInterval → unitInterval := fun s =>
    ⟨1 / 2 + (s : ℝ) / 4, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  let s3 : unitInterval → unitInterval := fun s =>
    ⟨3 / 4 + (s : ℝ) / 4, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  have hs0_cont : Continuous s0 := (continuous_subtype_val.div_const 4).subtype_mk _
  have hs1_cont : Continuous s1 := (continuous_const.add (continuous_subtype_val.div_const 4)).subtype_mk _
  have hs2_cont : Continuous s2 := (continuous_const.add (continuous_subtype_val.div_const 4)).subtype_mk _
  have hs3_cont : Continuous s3 := (continuous_const.add (continuous_subtype_val.div_const 4)).subtype_mk _
  -- Check `γ (s_i s)` on each quarter:
  have hγ_s0 : ∀ s : unitInterval, γ (s0 s) = (0, s) := fun s => by
    change ((eB.trans eR).trans (eT.symm.trans eL.symm)) (s0 s) = (0, s)
    rw [Path.trans_apply]; split_ifs with h1
    · rw [Path.trans_apply]; split_ifs with h2
      · ext
        · rfl
        · change 2 * (2 * ((s : ℝ) / 4)) = (s : ℝ); ring
      · exfalso; apply h2; change 2 * ((s : ℝ) / 4) ≤ 1 / 2; linarith [s.2.2]
    · exfalso; apply h1; change (s : ℝ) / 4 ≤ 1 / 2; linarith [s.2.2]
  have hγ_s1 : ∀ s : unitInterval, γ (s1 s) = (s, 1) := fun s => by
    change ((eB.trans eR).trans (eT.symm.trans eL.symm)) (s1 s) = (s, 1)
    rw [Path.trans_apply]; split_ifs with h1
    · rw [Path.trans_apply]; split_ifs with h2
      · have hs0 : (s : ℝ) = 0 := by
          have : 2 * (1 / 4 + (s : ℝ) / 4) ≤ 1 / 2 := h2
          linarith [s.2.1]
        ext
        · change (0 : ℝ) = (s : ℝ); linarith
        · change 2 * (2 * (1 / 4 + (s : ℝ) / 4)) = 1; linarith
      · ext
        · change 2 * (2 * (1 / 4 + (s : ℝ) / 4)) - 1 = (s : ℝ); ring
        · rfl
    · exfalso; apply h1; change 1 / 4 + (s : ℝ) / 4 ≤ 1 / 2; linarith [s.2.2]
  have hγ_s2 : ∀ s : unitInterval, γ (s2 s) = (1, unitInterval.symm s) := fun s => by
    change ((eB.trans eR).trans (eT.symm.trans eL.symm)) (s2 s) = (1, unitInterval.symm s)
    rw [Path.trans_apply]; split_ifs with h1
    · have hs0 : (s : ℝ) = 0 := by
        have : 1 / 2 + (s : ℝ) / 4 ≤ 1 / 2 := h1
        linarith [s.2.1]
      rw [Path.trans_apply]; split_ifs with h2
      · exfalso; have : 2 * (1 / 2 + (s : ℝ) / 4) ≤ 1 / 2 := h2; linarith
      · ext
        · change 2 * (2 * (1 / 2 + (s : ℝ) / 4)) - 1 = 1; linarith
        · change (1 : ℝ) = 1 - (s : ℝ); linarith
    · rw [Path.trans_apply]; split_ifs with h2
      · rw [Path.symm_apply]
        ext
        · rfl
        · change 1 - 2 * (2 * (1 / 2 + (s : ℝ) / 4) - 1) = 1 - (s : ℝ); ring
      · exfalso; apply h2; change 2 * (1 / 2 + (s : ℝ) / 4) - 1 ≤ 1 / 2; linarith [s.2.2]
  have hγ_s3 : ∀ s : unitInterval, γ (s3 s) = (unitInterval.symm s, 0) := fun s => by
    change ((eB.trans eR).trans (eT.symm.trans eL.symm)) (s3 s) = (unitInterval.symm s, 0)
    rw [Path.trans_apply]; split_ifs with h1
    · exfalso; have : 3 / 4 + (s : ℝ) / 4 ≤ 1 / 2 := h1; linarith [s.2.1]
    · rw [Path.trans_apply]; split_ifs with h2
      · have hs0 : (s : ℝ) = 0 := by
          have : 2 * (3 / 4 + (s : ℝ) / 4) - 1 ≤ 1 / 2 := h2
          linarith [s.2.1]
        rw [Path.symm_apply]
        ext
        · change (1 : ℝ) = 1 - (s : ℝ); linarith
        · change 1 - 2 * (2 * (3 / 4 + (s : ℝ) / 4) - 1) = 0; linarith
      · rw [Path.symm_apply]
        ext
        · change 1 - (2 * (2 * (3 / 4 + (s : ℝ) / 4) - 1) - 1) = 1 - (s : ℝ); ring
        · rfl
  have hd0 : θγ (s0 1) - θγ (s0 0) = θB 1 - θB 0 :=
    angle_lift_change_eq (hθγ_cont.comp hs0_cont) hθB fun s => by
      dsimp only [Function.comp_apply]
      rw [← hθγ_lift (s0 s)]
      change F (γ (s0 s)) = _
      rw [hγ_s0 s, hB s]
  have hd1 : θγ (s1 1) - θγ (s1 0) = θR 1 - θR 0 :=
    angle_lift_change_eq (hθγ_cont.comp hs1_cont) hθR fun s => by
      dsimp only [Function.comp_apply]
      rw [← hθγ_lift (s1 s)]
      change F (γ (s1 s)) = _
      rw [hγ_s1 s, hR s]
  have hd2 : θγ (s2 1) - θγ (s2 0) = θT 0 - θT 1 := by
    have h := angle_lift_change_eq (hθγ_cont.comp hs2_cont) (hθT.comp unitInterval.continuous_symm) fun s => by
      dsimp only [Function.comp_apply]
      rw [← hθγ_lift (s2 s)]
      change F (γ (s2 s)) = _
      rw [hγ_s2 s, hT (unitInterval.symm s)]
    simpa [unitInterval.symm] using h
  have hd3 : θγ (s3 1) - θγ (s3 0) = θL 0 - θL 1 := by
    have h := angle_lift_change_eq (hθγ_cont.comp hs3_cont) (hθL.comp unitInterval.continuous_symm) fun s => by
      dsimp only [Function.comp_apply]
      rw [← hθγ_lift (s3 s)]
      change F (γ (s3 s)) = _
      rw [hγ_s3 s, hL (unitInterval.symm s)]
    simpa [unitInterval.symm] using h
  have he0 : s0 0 = 0 := by ext; norm_num [s0]
  have he1 : s0 1 = s1 0 := by ext; norm_num [s0, s1]
  have he2 : s1 1 = s2 0 := by ext; norm_num [s1, s2]
  have he3 : s2 1 = s3 0 := by ext; norm_num [s2, s3]
  have he4 : s3 1 = 1 := by ext; norm_num [s3]
  rw [he0] at hd0; rw [← he1] at hd1; rw [← he2] at hd2; rw [← he3, he4] at hd3
  linarith

/-- Any invertible linear map `L : Plane ≃L[ℝ] Plane` pulls back the standard unit circle
`s ↦ ε (cos(2π s - 3π/4), sin(2π s - 3π/4))` to a loop of winding change `±2π ≠ 0`. -/
theorem winding_circle_linear_equiv (L : Plane ≃L[ℝ] Plane) {ε : ℝ} (hε : 0 < ε)
    {θ : unitInterval → ℝ} (hθ_cont : Continuous θ)
    (hθ_lift : ∀ s : unitInterval,
      let z : Plane := (ε * Real.cos (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4),
                        ε * Real.sin (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4))
      planeToC (L z) / (‖planeToC (L z)‖ : ℂ) = Complex.exp ((θ s : ℂ) * Complex.I)) :
    θ 1 - θ 0 ≠ 0 := by
  let c : unitInterval → Plane := fun s =>
    (ε * Real.cos (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4),
     ε * Real.sin (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4))
  have hc_cont : Continuous c :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))).prodMk
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
  have hc_ne : ∀ s : unitInterval, c s ≠ (0, 0) := fun s h0 => by
    have h1 : (c s).1 ^ 2 + (c s).2 ^ 2 = ε ^ 2 := by
      dsimp only [c]
      have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)
      nlinarith
    rw [h0] at h1; nlinarith [sq_pos_of_pos hε]
  have hc_loop : c 1 = c 0 := by
    dsimp only [c]
    have h1 : 2 * Real.pi * ((1 : unitInterval) : ℝ) - 3 * Real.pi / 4 =
        (2 * Real.pi * ((0 : unitInterval) : ℝ) - 3 * Real.pi / 4) + 2 * Real.pi := by
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]; ring
    rw [h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpos_case : ∀ (L' : Plane ≃L[ℝ] Plane), 0 < detPlane (L' : Plane →L[ℝ] Plane) →
      ∀ (θ' : unitInterval → ℝ), Continuous θ' →
        (∀ s : unitInterval, planeToC (L' (c s)) / (‖planeToC (L' (c s))‖ : ℂ) =
          Complex.exp ((θ' s : ℂ) * Complex.I)) →
        θ' 1 - θ' 0 = 2 * Real.pi := by
    intro L' hdet θ' hθ'_cont hθ'_lift
    obtain ⟨P, hP_cont, hP0, hP1, hPne⟩ := gl2_pos_path_to_id (L' : Plane →L[ℝ] Plane) hdet
    let F : unitInterval × unitInterval → ℂ := fun p =>
      P (p.1 : ℝ) (c p.2) / (‖P (p.1 : ℝ) (c p.2)‖ : ℂ)
    have hF_ne : ∀ p : unitInterval × unitInterval, P (p.1 : ℝ) (c p.2) ≠ 0 := fun p =>
      hPne p.1 p.1.2 (c p.2) (hc_ne p.2)
    have hF_cont : Continuous F := by
      have hPc : Continuous (fun p : unitInterval × unitInterval => P (p.1 : ℝ) (c p.2)) :=
        hP_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk (hc_cont.comp continuous_snd))
      exact hPc.div (Complex.continuous_ofReal.comp hPc.norm) fun p =>
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hF_ne p))
    have hF_norm : ∀ p : unitInterval × unitInterval, ‖F p‖ = 1 := fun p => by
      dsimp only [F]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hF_ne p))]
    let θ_id : unitInterval → ℝ := fun s => 2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4
    have hθ_id_cont : Continuous θ_id :=
      (continuous_const.mul continuous_subtype_val).sub continuous_const
    have hθ_id_lift : ∀ s : unitInterval, F (1, s) = Complex.exp ((θ_id s : ℂ) * Complex.I) := fun s => by
      dsimp only [F]
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, hP1]
      have hn : ‖planeToC (c s)‖ = ε := by
        have hsq : ‖planeToC (c s)‖ ^ 2 = ε ^ 2 := by
          rw [planeToC_norm_sq]; dsimp only [c]
          have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)
          nlinarith
        exact (sq_eq_sq₀ (norm_nonneg _) hε.le).mp hsq
      have hdiv : planeToC (c s) / (ε : ℂ) =
          ↑(Real.cos (θ_id s)) + ↑(Real.sin (θ_id s)) * Complex.I := by
        rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hε.ne')]
        apply Complex.ext
        · simp only [planeToC_re, c, θ_id, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
        · simp only [planeToC_im, c, θ_id, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [hn, hdiv, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    obtain ⟨θL, hθL_cont, hθL_lift⟩ :=
      exists_unitInterval_angle_lift (hF_cont.comp (continuous_id.prodMk continuous_const))
        (fun r => hF_norm (r, 0))
    have hθR_lift : ∀ r : unitInterval, F (r, 1) = Complex.exp ((θL r : ℂ) * Complex.I) := fun r => by
      have : F (r, 1) = F (r, 0) := by dsimp only [F]; rw [hc_loop]
      rw [this]; exact hθL_lift r
    have hbox := winding_zero_of_box_homotopy hF_cont hF_norm hθ'_cont hθL_cont hθ_id_cont hθL_cont
      (fun s => by dsimp only [F]; rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, hP0]; exact hθ'_lift s)
      hθR_lift hθ_id_lift hθL_lift
    have hid_chg : θ_id 1 - θ_id 0 = 2 * Real.pi := by dsimp only [θ_id]; simp
    linarith
  have hdet_ne : detPlane (L : Plane →L[ℝ] Plane) ≠ 0 := detPlane_ne_zero_of_equiv L
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · let L' : Plane ≃L[ℝ] Plane := L.trans conjPlaneEquiv
    have hdet' : 0 < detPlane (L' : Plane →L[ℝ] Plane) := by
      have hcalc : detPlane (L' : Plane →L[ℝ] Plane) = -detPlane (L : Plane →L[ℝ] Plane) := by
        have hcj : ∀ z : Plane, conjPlaneEquiv z = (z.1, -z.2) := fun _ => rfl
        simp only [detPlane, L', ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, hcj]
        ring
      linarith
    have hneg_lift : ∀ s : unitInterval,
        planeToC (L' (c s)) / (‖planeToC (L' (c s))‖ : ℂ) =
          Complex.exp (((-θ s : ℝ) : ℂ) * Complex.I) := fun s => by
      have h1 : planeToC (L' (c s)) = star (planeToC (L (c s))) := planeToC_conjPlane (L (c s))
      rw [h1, norm_star]
      calc star (planeToC (L (c s))) / (‖planeToC (L (c s))‖ : ℂ)
          = star (planeToC (L (c s)) / (‖planeToC (L (c s))‖ : ℂ)) := by
            rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
        _ = star (Complex.exp ((θ s : ℂ) * Complex.I)) := by rw [hθ_lift s]
        _ = Complex.exp (((-θ s : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
              Complex.conj_I, Complex.ofReal_neg]; ring_nf
    have h2pi := hpos_case L' hdet' (fun s => -θ s) hθ_cont.neg hneg_lift
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith
  · have h2pi := hpos_case L hpos θ hθ_cont hθ_lift
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith

/-- On a rectangle `[0, a] × [-b, b]` punctured at `(x₀, 0)` (`0 < x₀ < a`, `0 < b`),
for any `0 < ε < min x₀ (min (a - x₀) b)` and any map `G : ℝ × ℝ → ℂ` that is continuous and
unit-norm on `[0, a] × [-b, b] \ {(x₀, 0)}`, the winding change around the small circle
`s ↦ (x₀ + ε cos(2π s - 3π/4), ε sin(2π s - 3π/4))` equals the sum of the winding changes
along the four outer sides (Bottom + Right + Top + Left, oriented counterclockwise). -/
theorem rect_puncture_winding_eq
    {a b x₀ ε : ℝ} (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < a) (hb_pos : 0 < b)
    (hε_pos : 0 < ε) (hε_l : ε < x₀) (hε_r : ε < a - x₀) (hε_v : ε < b)
    (G : ℝ × ℝ → ℂ)
    (hG_cont : ContinuousOn G {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 a ∧ p.2 ∈ Set.Icc (-b) b ∧ p ≠ (x₀, 0)})
    (hG_norm : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc 0 a → p.2 ∈ Set.Icc (-b) b → p ≠ (x₀, 0) → ‖G p‖ = 1)
    {θ_in θB θR θT θL : unitInterval → ℝ}
    (hθ_in : Continuous θ_in) (hθB : Continuous θB) (hθR : Continuous θR)
    (hθT : Continuous θT) (hθL : Continuous θL)
    (h_in : ∀ s : unitInterval,
      G (x₀ + ε * Real.cos (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4),
         ε * Real.sin (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)) =
        Complex.exp ((θ_in s : ℂ) * Complex.I))
    (hB : ∀ s : unitInterval, G ((s : ℝ) * a, -b) = Complex.exp ((θB s : ℂ) * Complex.I))
    (hR : ∀ s : unitInterval, G (a, (2 * (s : ℝ) - 1) * b) = Complex.exp ((θR s : ℂ) * Complex.I))
    (hT : ∀ s : unitInterval, G ((1 - (s : ℝ)) * a, b) = Complex.exp ((θT s : ℂ) * Complex.I))
    (hL : ∀ s : unitInterval, G (0, (1 - 2 * (s : ℝ)) * b) = Complex.exp ((θL s : ℂ) * Complex.I)) :
    θ_in 1 - θ_in 0 = (θB 1 - θB 0) + (θR 1 - θR 0) + (θT 1 - θT 0) + (θL 1 - θL 0) := by
  let arcPt : ℝ → ℝ × ℝ := fun α => (x₀ + ε * Real.cos α, ε * Real.sin α)
  let trapMap : (unitInterval → ℝ × ℝ) → (unitInterval → ℝ × ℝ) →
      unitInterval × unitInterval → ℝ × ℝ := fun inner outer p =>
    ((1 - (p.1 : ℝ)) * (inner p.2).1 + (p.1 : ℝ) * (outer p.2).1,
     (1 - (p.1 : ℝ)) * (inner p.2).2 + (p.1 : ℝ) * (outer p.2).2)
  have htrap_cont : ∀ (inner outer : unitInterval → ℝ × ℝ),
      Continuous inner → Continuous outer → Continuous (trapMap inner outer) := fun inner outer hi ho => by
    have h1 : Continuous (fun p : unitInterval × unitInterval => 1 - (p.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((h1.mul (continuous_fst.comp (hi.comp continuous_snd))).add
            (h2.mul (continuous_fst.comp (ho.comp continuous_snd)))).prodMk
          ((h1.mul (continuous_snd.comp (hi.comp continuous_snd))).add
            (h2.mul (continuous_snd.comp (ho.comp continuous_snd))))
  let inB : unitInterval → ℝ × ℝ := fun s => arcPt (-3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2))
  let inR : unitInterval → ℝ × ℝ := fun s => arcPt (-Real.pi / 4 + (s : ℝ) * (Real.pi / 2))
  let inT : unitInterval → ℝ × ℝ := fun s => arcPt (Real.pi / 4 + (s : ℝ) * (Real.pi / 2))
  let inL : unitInterval → ℝ × ℝ := fun s => arcPt (3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2))
  let outB : unitInterval → ℝ × ℝ := fun s => ((s : ℝ) * a, -b)
  let outR : unitInterval → ℝ × ℝ := fun s => (a, (2 * (s : ℝ) - 1) * b)
  let outT : unitInterval → ℝ × ℝ := fun s => ((1 - (s : ℝ)) * a, b)
  let outL : unitInterval → ℝ × ℝ := fun s => (0, (1 - 2 * (s : ℝ)) * b)
  have harc_cont : Continuous arcPt :=
    (continuous_const.add (continuous_const.mul Real.continuous_cos)).prodMk
      (continuous_const.mul Real.continuous_sin)
  have hinB_cont : Continuous inB := harc_cont.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))
  have hinR_cont : Continuous inR := harc_cont.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))
  have hinT_cont : Continuous inT := harc_cont.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))
  have hinL_cont : Continuous inL := harc_cont.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))
  have houtB_cont : Continuous outB := (continuous_subtype_val.mul continuous_const).prodMk continuous_const
  have houtR_cont : Continuous outR := continuous_const.prodMk (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const)
  have houtT_cont : Continuous outT := ((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk continuous_const
  have houtL_cont : Continuous outL := continuous_const.prodMk ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const)
  have harc_in_rect : ∀ α : ℝ, (arcPt α).1 ∈ Set.Icc 0 a ∧ (arcPt α).2 ∈ Set.Icc (-b) b := fun α => by
    dsimp only [arcPt]
    have hc := Real.neg_one_le_cos α; have hc' := Real.cos_le_one α
    have hs := Real.neg_one_le_sin α; have hs' := Real.sin_le_one α
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hconv_rect : ∀ (p q : ℝ × ℝ) (t : unitInterval),
      p.1 ∈ Set.Icc 0 a → p.2 ∈ Set.Icc (-b) b →
      q.1 ∈ Set.Icc 0 a → q.2 ∈ Set.Icc (-b) b →
      ((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1) ∈ Set.Icc 0 a ∧
      ((1 - (t : ℝ)) * p.2 + (t : ℝ) * q.2) ∈ Set.Icc (-b) b := fun p q t hp1 hp2 hq1 hq2 => by
    have ht0 := t.2.1; have ht1 := t.2.2
    exact ⟨⟨by nlinarith [hp1.1, hq1.1], by nlinarith [hp1.2, hq1.2]⟩,
           ⟨by nlinarith [hp2.1, hq2.1], by nlinarith [hp2.2, hq2.2]⟩⟩
  have hsin_B : ∀ s : unitInterval, Real.sin (-3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2)) < 0 := fun s => by
    have hlo : -Real.pi < -3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2) := by nlinarith [Real.pi_pos, s.2.1]
    have hhi : -3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2) < 0 := by nlinarith [Real.pi_pos, s.2.2]
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(-3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2))) (by linarith)
    rw [Real.sin_neg] at this; linarith
  have hcos_R : ∀ s : unitInterval, 0 < Real.cos (-Real.pi / 4 + (s : ℝ) * (Real.pi / 2)) := fun s =>
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, s.2.1], by nlinarith [Real.pi_pos, s.2.2]⟩
  have hsin_T : ∀ s : unitInterval, 0 < Real.sin (Real.pi / 4 + (s : ℝ) * (Real.pi / 2)) := fun s =>
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, s.2.1]) (by nlinarith [Real.pi_pos, s.2.2])
  have hcos_L : ∀ s : unitInterval, Real.cos (3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2)) < 0 := fun s => by
    have h1 : 3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2) =
        (-Real.pi / 4 + (s : ℝ) * (Real.pi / 2)) + Real.pi := by ring
    rw [h1, Real.cos_add_pi]; linarith [hcos_R s]
  have hB_mem : ∀ p, (trapMap inB outB p).1 ∈ Set.Icc 0 a ∧ (trapMap inB outB p).2 ∈ Set.Icc (-b) b ∧
      trapMap inB outB p ≠ (x₀, 0) := fun p => by
    have hr := hconv_rect (inB p.2) (outB p.2) p.1 (harc_in_rect _).1 (harc_in_rect _).2
      ⟨by dsimp only [outB]; nlinarith [p.2.2.1], by dsimp only [outB]; nlinarith [p.2.2.2]⟩
      ⟨by dsimp only [outB]; linarith, by dsimp only [outB]; linarith⟩
    refine ⟨hr.1, hr.2, fun h0 => ?_⟩
    have hy : (trapMap inB outB p).2 = 0 := congrArg Prod.snd h0
    dsimp only [trapMap, inB, outB, arcPt] at hy
    have h1 : ε * Real.sin (-3 * Real.pi / 4 + (p.2 : ℝ) * (Real.pi / 2)) < 0 :=
      mul_neg_of_pos_of_neg hε_pos (hsin_B p.2)
    have hp0 := p.1.2.1; have hp1 := p.1.2.2
    rcases eq_or_lt_of_le hp0 with h0' | hpos <;> nlinarith
  have hR_mem : ∀ p, (trapMap inR outR p).1 ∈ Set.Icc 0 a ∧ (trapMap inR outR p).2 ∈ Set.Icc (-b) b ∧
      trapMap inR outR p ≠ (x₀, 0) := fun p => by
    have hr := hconv_rect (inR p.2) (outR p.2) p.1 (harc_in_rect _).1 (harc_in_rect _).2
      ⟨by dsimp only [outR]; linarith, by dsimp only [outR]; linarith⟩
      ⟨by dsimp only [outR]; nlinarith [p.2.2.1], by dsimp only [outR]; nlinarith [p.2.2.2]⟩
    refine ⟨hr.1, hr.2, fun h0 => ?_⟩
    have hx : (trapMap inR outR p).1 = x₀ := congrArg Prod.fst h0
    dsimp only [trapMap, inR, outR, arcPt] at hx
    have h1 : 0 < ε * Real.cos (-Real.pi / 4 + (p.2 : ℝ) * (Real.pi / 2)) :=
      mul_pos hε_pos (hcos_R p.2)
    have hp0 := p.1.2.1; have hp1 := p.1.2.2
    rcases eq_or_lt_of_le hp0 with h0' | hpos <;> nlinarith
  have hT_mem : ∀ p, (trapMap inT outT p).1 ∈ Set.Icc 0 a ∧ (trapMap inT outT p).2 ∈ Set.Icc (-b) b ∧
      trapMap inT outT p ≠ (x₀, 0) := fun p => by
    have hr := hconv_rect (inT p.2) (outT p.2) p.1 (harc_in_rect _).1 (harc_in_rect _).2
      ⟨by dsimp only [outT]; nlinarith [p.2.2.2], by dsimp only [outT]; nlinarith [p.2.2.1]⟩
      ⟨by dsimp only [outT]; linarith, by dsimp only [outT]; linarith⟩
    refine ⟨hr.1, hr.2, fun h0 => ?_⟩
    have hy : (trapMap inT outT p).2 = 0 := congrArg Prod.snd h0
    dsimp only [trapMap, inT, outT, arcPt] at hy
    have h1 : 0 < ε * Real.sin (Real.pi / 4 + (p.2 : ℝ) * (Real.pi / 2)) :=
      mul_pos hε_pos (hsin_T p.2)
    have hp0 := p.1.2.1; have hp1 := p.1.2.2
    rcases eq_or_lt_of_le hp0 with h0' | hpos <;> nlinarith
  have hL_mem : ∀ p, (trapMap inL outL p).1 ∈ Set.Icc 0 a ∧ (trapMap inL outL p).2 ∈ Set.Icc (-b) b ∧
      trapMap inL outL p ≠ (x₀, 0) := fun p => by
    have hr := hconv_rect (inL p.2) (outL p.2) p.1 (harc_in_rect _).1 (harc_in_rect _).2
      ⟨by dsimp only [outL]; linarith, by dsimp only [outL]; linarith⟩
      ⟨by dsimp only [outL]; nlinarith [p.2.2.2], by dsimp only [outL]; nlinarith [p.2.2.1]⟩
    refine ⟨hr.1, hr.2, fun h0 => ?_⟩
    have hx : (trapMap inL outL p).1 = x₀ := congrArg Prod.fst h0
    dsimp only [trapMap, inL, outL, arcPt] at hx
    have h1 : ε * Real.cos (3 * Real.pi / 4 + (p.2 : ℝ) * (Real.pi / 2)) < 0 :=
      mul_neg_of_pos_of_neg hε_pos (hcos_L p.2)
    have hp0 := p.1.2.1; have hp1 := p.1.2.2
    rcases eq_or_lt_of_le hp0 with h0' | hpos <;> nlinarith
  let FB : unitInterval × unitInterval → ℂ := fun p => G (trapMap inB outB p)
  let FR : unitInterval × unitInterval → ℂ := fun p => G (trapMap inR outR p)
  let FT : unitInterval × unitInterval → ℂ := fun p => G (trapMap inT outT p)
  let FL : unitInterval × unitInterval → ℂ := fun p => G (trapMap inL outL p)
  have hFB_cont : Continuous FB := hG_cont.comp_continuous (htrap_cont inB outB hinB_cont houtB_cont) hB_mem
  have hFR_cont : Continuous FR := hG_cont.comp_continuous (htrap_cont inR outR hinR_cont houtR_cont) hR_mem
  have hFT_cont : Continuous FT := hG_cont.comp_continuous (htrap_cont inT outT hinT_cont houtT_cont) hT_mem
  have hFL_cont : Continuous FL := hG_cont.comp_continuous (htrap_cont inL outL hinL_cont houtL_cont) hL_mem
  have hdiag_BR : ∀ r : unitInterval, FR (r, 0) = FB (r, 1) := fun r => by
    have hin : inR 0 = inB 1 := by
      dsimp only [inR, inB, arcPt]
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      have ha : -Real.pi / 4 + 0 * (Real.pi / 2) = -3 * Real.pi / 4 + 1 * (Real.pi / 2) := by ring
      rw [ha]
    have hout : outR 0 = outB 1 := by
      dsimp only [outR, outB]
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      ext <;> ring
    dsimp only [FR, FB, trapMap]; rw [hin, hout]
  have hdiag_RT : ∀ r : unitInterval, FT (r, 0) = FR (r, 1) := fun r => by
    have hin : inT 0 = inR 1 := by
      dsimp only [inT, inR, arcPt]
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      have ha : Real.pi / 4 + 0 * (Real.pi / 2) = -Real.pi / 4 + 1 * (Real.pi / 2) := by ring
      rw [ha]
    have hout : outT 0 = outR 1 := by
      dsimp only [outT, outR]
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      ext <;> ring
    dsimp only [FT, FR, trapMap]; rw [hin, hout]
  have hdiag_TL : ∀ r : unitInterval, FL (r, 0) = FT (r, 1) := fun r => by
    have hin : inL 0 = inT 1 := by
      dsimp only [inL, inT, arcPt]
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      have ha : 3 * Real.pi / 4 + 0 * (Real.pi / 2) = Real.pi / 4 + 1 * (Real.pi / 2) := by ring
      rw [ha]
    have hout : outL 0 = outT 1 := by
      dsimp only [outL, outT]
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      ext <;> ring
    dsimp only [FL, FT, trapMap]; rw [hin, hout]
  have hdiag_LB : ∀ r : unitInterval, FB (r, 0) = FL (r, 1) := fun r => by
    have hin : inB 0 = inL 1 := by
      dsimp only [inB, inL, arcPt]
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      have ha : 3 * Real.pi / 4 + 1 * (Real.pi / 2) =
          (-3 * Real.pi / 4 + 0 * (Real.pi / 2)) + 2 * Real.pi := by ring
      rw [ha, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hout : outB 0 = outL 1 := by
      dsimp only [outB, outL]
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]
      ext <;> ring
    dsimp only [FB, FL, trapMap]; rw [hin, hout]
  obtain ⟨θd0, hθd0_c, hθd0_l⟩ := exists_unitInterval_angle_lift
    (hFB_cont.comp (continuous_id.prodMk continuous_const))
    (fun r => let h := hB_mem (r, 0); hG_norm _ h.1 h.2.1 h.2.2)
  obtain ⟨θd1, hθd1_c, hθd1_l⟩ := exists_unitInterval_angle_lift
    (hFB_cont.comp (continuous_id.prodMk continuous_const))
    (fun r => let h := hB_mem (r, 1); hG_norm _ h.1 h.2.1 h.2.2)
  obtain ⟨θd2, hθd2_c, hθd2_l⟩ := exists_unitInterval_angle_lift
    (hFR_cont.comp (continuous_id.prodMk continuous_const))
    (fun r => let h := hR_mem (r, 1); hG_norm _ h.1 h.2.1 h.2.2)
  obtain ⟨θd3, hθd3_c, hθd3_l⟩ := exists_unitInterval_angle_lift
    (hFT_cont.comp (continuous_id.prodMk continuous_const))
    (fun r => let h := hT_mem (r, 1); hG_norm _ h.1 h.2.1 h.2.2)
  let qB : unitInterval → unitInterval := fun s => ⟨(s : ℝ) / 4, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  let qR : unitInterval → unitInterval := fun s => ⟨1 / 4 + (s : ℝ) / 4, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  let qT : unitInterval → unitInterval := fun s => ⟨1 / 2 + (s : ℝ) / 4, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  let qL : unitInterval → unitInterval := fun s => ⟨3 / 4 + (s : ℝ) / 4, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  have hqB_c : Continuous qB := (continuous_subtype_val.div_const 4).subtype_mk _
  have hqR_c : Continuous qR := (continuous_const.add (continuous_subtype_val.div_const 4)).subtype_mk _
  have hqT_c : Continuous qT := (continuous_const.add (continuous_subtype_val.div_const 4)).subtype_mk _
  have hqL_c : Continuous qL := (continuous_const.add (continuous_subtype_val.div_const 4)).subtype_mk _
  have hboxB := winding_zero_of_box_homotopy hFB_cont
    (fun p => let h := hB_mem p; hG_norm _ h.1 h.2.1 h.2.2)
    (hθ_in.comp hqB_c) hθd1_c hθB hθd0_c
    (fun s => by
      have h0 : trapMap inB outB (0, s) =
          arcPt (2 * Real.pi * (qB s : ℝ) - 3 * Real.pi / 4) := by
        dsimp only [trapMap, inB, qB, arcPt]
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
        have ha : -3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2) =
            2 * Real.pi * ((s : ℝ) / 4) - 3 * Real.pi / 4 := by ring
        rw [ha]; ext <;> (dsimp only; ring)
      change G (trapMap inB outB (0, s)) = _; rw [h0]; exact h_in (qB s))
    hθd1_l
    (fun s => by
      have h1 : trapMap inB outB (1, s) = ((s : ℝ) * a, -b) := by
        dsimp only [trapMap, outB]; rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
        ext <;> (dsimp only; ring)
      change G (trapMap inB outB (1, s)) = _; rw [h1]; exact hB s)
    hθd0_l
  have hboxR := winding_zero_of_box_homotopy hFR_cont
    (fun p => let h := hR_mem p; hG_norm _ h.1 h.2.1 h.2.2)
    (hθ_in.comp hqR_c) hθd2_c hθR hθd1_c
    (fun s => by
      have h0 : trapMap inR outR (0, s) =
          arcPt (2 * Real.pi * (qR s : ℝ) - 3 * Real.pi / 4) := by
        dsimp only [trapMap, inR, qR, arcPt]
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
        have ha : -Real.pi / 4 + (s : ℝ) * (Real.pi / 2) =
            2 * Real.pi * (1 / 4 + (s : ℝ) / 4) - 3 * Real.pi / 4 := by ring
        rw [ha]; ext <;> (dsimp only; ring)
      change G (trapMap inR outR (0, s)) = _; rw [h0]; exact h_in (qR s))
    hθd2_l
    (fun s => by
      have h1 : trapMap inR outR (1, s) = (a, (2 * (s : ℝ) - 1) * b) := by
        dsimp only [trapMap, outR]; rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
        ext <;> (dsimp only; ring)
      change G (trapMap inR outR (1, s)) = _; rw [h1]; exact hR s)
    (fun r => (hdiag_BR r).trans (hθd1_l r))
  have hboxT := winding_zero_of_box_homotopy hFT_cont
    (fun p => let h := hT_mem p; hG_norm _ h.1 h.2.1 h.2.2)
    (hθ_in.comp hqT_c) hθd3_c hθT hθd2_c
    (fun s => by
      have h0 : trapMap inT outT (0, s) =
          arcPt (2 * Real.pi * (qT s : ℝ) - 3 * Real.pi / 4) := by
        dsimp only [trapMap, inT, qT, arcPt]
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
        have ha : Real.pi / 4 + (s : ℝ) * (Real.pi / 2) =
            2 * Real.pi * (1 / 2 + (s : ℝ) / 4) - 3 * Real.pi / 4 := by ring
        rw [ha]; ext <;> (dsimp only; ring)
      change G (trapMap inT outT (0, s)) = _; rw [h0]; exact h_in (qT s))
    hθd3_l
    (fun s => by
      have h1 : trapMap inT outT (1, s) = ((1 - (s : ℝ)) * a, b) := by
        dsimp only [trapMap, outT]; rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
        ext <;> (dsimp only; ring)
      change G (trapMap inT outT (1, s)) = _; rw [h1]; exact hT s)
    (fun r => (hdiag_RT r).trans (hθd2_l r))
  have hboxL := winding_zero_of_box_homotopy hFL_cont
    (fun p => let h := hL_mem p; hG_norm _ h.1 h.2.1 h.2.2)
    (hθ_in.comp hqL_c) hθd0_c hθL hθd3_c
    (fun s => by
      have h0 : trapMap inL outL (0, s) =
          arcPt (2 * Real.pi * (qL s : ℝ) - 3 * Real.pi / 4) := by
        dsimp only [trapMap, inL, qL, arcPt]
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
        have ha : 3 * Real.pi / 4 + (s : ℝ) * (Real.pi / 2) =
            2 * Real.pi * (3 / 4 + (s : ℝ) / 4) - 3 * Real.pi / 4 := by ring
        rw [ha]; ext <;> (dsimp only; ring)
      change G (trapMap inL outL (0, s)) = _; rw [h0]; exact h_in (qL s))
    (fun r => (hdiag_LB r).symm.trans (hθd0_l r))
    (fun s => by
      have h1 : trapMap inL outL (1, s) = (0, (1 - 2 * (s : ℝ)) * b) := by
        dsimp only [trapMap, outL]; rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
        ext <;> (dsimp only; ring)
      change G (trapMap inL outL (1, s)) = _; rw [h1]; exact hL s)
    (fun r => (hdiag_TL r).trans (hθd3_l r))
  have hq0 : qB 0 = 0 := by ext; norm_num [qB]
  have hq1 : qB 1 = qR 0 := by ext; norm_num [qB, qR]
  have hq2 : qR 1 = qT 0 := by ext; norm_num [qR, qT]
  have hq3 : qT 1 = qL 0 := by ext; norm_num [qT, qL]
  have hq4 : qL 1 = 1 := by ext; norm_num [qL]
  simp only [Function.comp_apply] at hboxB hboxR hboxT hboxL
  rw [hq0] at hboxB; rw [← hq1] at hboxR; rw [← hq2] at hboxT; rw [← hq3, hq4] at hboxL
  linarith

end WindingCalculus

/-! ## Section 2: Absence of Embedded `S¹` Boundary Collars in `BAll S` -/

section NoS1BoundaryCollar

/-- **No embedded `S¹` boundary collar in `BAll S`**:
there is no continuous `1`-periodic boundary collar `H : [0, 1] × ℝ → BAll S` that maps
`{0} × ℝ` outside `inclIntToAll S '' BRegSet S`, maps `(0, 1] × ℝ` into
`inclIntToAll S '' BRegSet S`, is injective modulo `ℤ` in the second coordinate, has open
image `H '' {(ρ, t) | ρ < 1}` in `BAll S`, and smoothly immerses a neighborhood of `(1/2, 0)`
into a regular slice chart `C₀`.

Proof:
1. Pull back a global monopole `Φ : BAll S → ℂ` (from `exists_global_monopole_BAll C₀`) centered
   at `b₀ = H (1/2, 0)` and identically `1` outside `inclIntToAll S '' BRegSet S`.
2. Modify `Φ` on the compact sub-collar `H ([0, 3/4] × ℝ)` to `Ψ (H (ρ, t)) := Φ (H (3/4, t))`,
   removing the puncture at `b₀` to obtain a globally continuous unit-norm map `Ψ : BReg S → ℂ`.
3. By simple connectedness of `BReg S` (`instSimplyConnectedBReg S`), the loop
   `t ↦ Φ (H (3/4, t - 1/2))` has winding change `0`, so the boundary of the rectangle
   `[0, 3/4] × [-1/2, 1/2]` has total winding change `0`.
4. Four radial box-homotopies inside `[0, 3/4] × [-1/2, 1/2] \ {(1/2, 0)}` equate this boundary
   winding to the winding on a tiny circle around `(1/2, 0)`, which equals `±2π ≠ 0` by
   `dipole_cancel` and `winding_circle_linear_equiv`, contradiction. -/
theorem no_s1_boundary_collar {S : SmoothVacuumBlackHoleExterior}
    (H : unitInterval × ℝ → BAll S)
    (hH_cont : Continuous H)
    (hH_per : ∀ (ρ : unitInterval) (t : ℝ), H (ρ, t + 1) = H (ρ, t))
    (hH_bdy : ∀ t : ℝ, H (0, t) ∉ inclIntToAll S '' BRegSet S)
    (hH_int : ∀ (ρ : unitInterval), 0 < (ρ : ℝ) → ∀ t : ℝ,
      H (ρ, t) ∈ inclIntToAll S '' BRegSet S)
    (hH_inj : ∀ (ρ₁ ρ₂ : unitInterval) (t₁ t₂ : ℝ),
      H (ρ₁, t₁) = H (ρ₂, t₂) → ρ₁ = ρ₂ ∧ ∃ k : ℤ, t₁ = t₂ + k)
    (hH_open : IsOpen (H '' {p : unitInterval × ℝ | (p.1 : ℝ) < 1}))
    {q₀ : S.SliceInt} (C₀ : RegularSliceChart S q₀)
    (hH_center : H (⟨1 / 2, by norm_num⟩, 0) = inclIntToAll S (qInt S q₀))
    (L : Plane ≃L[ℝ] Plane)
    (f : Plane → Plane) (hf0 : f (0, 0) = (0, 0))
    (hfd : HasFDerivAt f (L : Plane →L[ℝ] Plane) (0, 0))
    (hf_eq : ∀ᶠ w : Plane in 𝓝 (0, 0),
      ∃ hρ : 1 / 2 + w.1 ∈ Set.Icc (0 : ℝ) 1,
        H (⟨1 / 2 + w.1, hρ⟩, w.2) = inclIntToAll S (qInt S (C₀.sliceMap (f w)))) :
    False := by
  -- Integer periodicity helper for `H`.
  have hH_per_z : ∀ (k : ℤ) (ρ : unitInterval) (t : ℝ), H (ρ, t + k) = H (ρ, t) := by
    intro k ρ
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h1, hH_per, ih]
    | pred n ih =>
      intro t
      have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [← hH_per, h1, ih]
  have hH_shift_01 : ∀ (ρ : unitInterval) (t : ℝ),
      ∃ t' ∈ Set.Icc (0 : ℝ) 1, H (ρ, t') = H (ρ, t) := fun ρ t => by
    refine ⟨t - ⌊t⌋, ⟨sub_nonneg.mpr (Int.floor_le t),
      by linarith [Int.lt_floor_add_one t]⟩, ?_⟩
    have h1 := hH_per_z (⌊t⌋) ρ (t - ⌊t⌋)
    rw [sub_add_cancel] at h1
    exact h1.symm
  -- Step 1: Global monopole `Φ : BAll S → ℂ` centered at `b₀ = inclIntToAll S (qInt S q₀)`.
  let b₀ : BAll S := inclIntToAll S (qInt S q₀)
  obtain ⟨Φ, r_k, hrk_pos, _, hΦ_cont, hΦ_norm, hΦ_near, hΦ_out⟩ := exists_global_monopole_BAll C₀
  -- Step 2: Puncture-free continuous unit-norm map `Ψ : BReg S → ℂ` agreeing with `Φ` at `ρ = 3/4`.
  let ρ₃₄ : unitInterval := ⟨3 / 4, by norm_num⟩
  let ρ₁₂ : unitInterval := ⟨1 / 2, by norm_num⟩
  let C₃₄ : Set (unitInterval × ℝ) :=
    {ρ : unitInterval | (ρ : ℝ) ≤ 3 / 4} ×ˢ Set.Icc (0 : ℝ) 1
  have hC₃₄_comp : IsCompact C₃₄ :=
    (isClosed_le continuous_subtype_val continuous_const).isCompact.prod isCompact_Icc
  let S₁ : Set (BAll S) := H '' C₃₄
  have hS₁_comp : IsCompact S₁ := hC₃₄_comp.image hH_cont
  have hS₁_closed : IsClosed S₁ := hS₁_comp.isClosed
  have hS₁_eq : S₁ = H '' {p : unitInterval × ℝ | (p.1 : ℝ) ≤ 3 / 4} := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp.1, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t', ht', heq⟩ := hH_shift_01 p.1 p.2
      exact ⟨(p.1, t'), ⟨hp, ht'⟩, heq⟩
  let K_ring : Set (BAll S) :=
    H '' ({ρ : unitInterval | 3 / 4 ≤ (ρ : ℝ)} ×ˢ Set.Icc (0 : ℝ) 1)
  have hKring_closed : IsClosed K_ring :=
    (((isClosed_le continuous_const continuous_subtype_val).isCompact.prod isCompact_Icc).image
      hH_cont).isClosed
  let U₃₄ : Set (BAll S) := H '' {p : unitInterval × ℝ | (p.1 : ℝ) < 3 / 4}
  have hU₃₄_eq : U₃₄ = (H '' {p : unitInterval × ℝ | (p.1 : ℝ) < 1}) \ K_ring := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩
      have hp_lt : (p.1 : ℝ) < 3 / 4 := hp
      refine ⟨⟨p, lt_trans hp_lt (by norm_num), rfl⟩, ?_⟩
      rintro ⟨p', hp', heq⟩
      have hρ := (hH_inj p'.1 p.1 p'.2 p.2 heq).1
      have hval : (p'.1 : ℝ) = (p.1 : ℝ) := congrArg Subtype.val hρ
      have hp'_ge : 3 / 4 ≤ (p'.1 : ℝ) := hp'.1
      linarith
    · rintro ⟨⟨p, hp, rfl⟩, hnotK⟩
      by_cases hlt : (p.1 : ℝ) < 3 / 4
      · exact ⟨p, hlt, rfl⟩
      · exfalso; apply hnotK
        obtain ⟨t', ht', heq⟩ := hH_shift_01 p.1 p.2
        exact ⟨(p.1, t'), ⟨le_of_not_gt hlt, ht'⟩, heq⟩
  have hU₃₄_open : IsOpen U₃₄ := hU₃₄_eq ▸ hH_open.sdiff hKring_closed
  -- Auxiliary function `g_col : BAll S → ℂ` sending `H(ρ, t) ↦ Φ (H(3/4, t))` on `S₁`.
  have hH34_ne_b0 : ∀ t : ℝ, H (ρ₃₄, t) ≠ b₀ := fun t heq => by
    have hρ := (hH_inj ρ₃₄ ρ₁₂ t 0 (heq.trans hH_center.symm)).1
    have : (3 / 4 : ℝ) = 1 / 2 := congrArg Subtype.val hρ
    norm_num at this
  let g_col : BAll S → ℂ := fun x =>
    if h : x ∈ S₁ then Φ (H (ρ₃₄, h.choose.2)) else 1
  have hg_col_eq : ∀ (ρ : unitInterval) (t : ℝ), (ρ : ℝ) ≤ 3 / 4 →
      g_col (H (ρ, t)) = Φ (H (ρ₃₄, t)) := fun ρ t hρ => by
    have hx : H (ρ, t) ∈ S₁ := by rw [hS₁_eq]; exact ⟨(ρ, t), hρ, rfl⟩
    dsimp only [g_col]; simp only [hx, ↓reduceDIte]
    obtain ⟨_, k, hk⟩ := hH_inj hx.choose.1 ρ hx.choose.2 t hx.choose_spec.2
    rw [hk, hH_per_z k ρ₃₄ t]
  have hg_col_cont : ContinuousOn g_col S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    -- `H` restricted to compact `C₃₄` is a closed surjective map onto `S₁`.
    let q_H : C₃₄ → S₁ := fun p => ⟨H p.1, ⟨p.1, p.2, rfl⟩⟩
    have hq_cont : Continuous q_H := (hH_cont.comp continuous_subtype_val).subtype_mk _
    have hq_surj : Function.Surjective q_H := fun ⟨_, p, hp, rfl⟩ => ⟨⟨p, hp⟩, rfl⟩
    have : CompactSpace C₃₄ := isCompact_iff_compactSpace.mp hC₃₄_comp
    have hq_closed : IsClosedMap q_H := fun K hK => (hK.isCompact.image hq_cont).isClosed
    have hcomp_cont : Continuous (S₁.domRestrict g_col ∘ q_H) := by
      have hfn : S₁.domRestrict g_col ∘ q_H = fun p : C₃₄ => Φ (H (ρ₃₄, p.1.2)) := by
        funext p; exact hg_col_eq p.1.1 p.1.2 p.2.1
      rw [hfn]
      have hH34_cont : Continuous (fun p : C₃₄ => H (ρ₃₄, p.1.2)) :=
        hH_cont.comp (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
      exact hΦ_cont.comp_continuous hH34_cont fun p => hH34_ne_b0 p.1.2
    rw [continuous_iff_isClosed]
    intro Z hZ
    have hpre_closed : IsClosed (q_H ⁻¹' (S₁.domRestrict g_col ⁻¹' Z)) :=
      hZ.preimage hcomp_cont
    have himg : q_H '' (q_H ⁻¹' (S₁.domRestrict g_col ⁻¹' Z)) = S₁.domRestrict g_col ⁻¹' Z :=
      Set.image_preimage_eq _ hq_surj
    rw [← himg]
    exact hq_closed _ hpre_closed
  -- Define global `Ψ : BReg S → ℂ` on `BReg S = F₁ ∪ F₂`.
  let F₁ : Set (BReg S) := {b : BReg S | inclIntToAll S b.1 ∈ S₁}
  let F₂ : Set (BReg S) := {b : BReg S | inclIntToAll S b.1 ∉ U₃₄}
  have hF₁_closed : IsClosed F₁ :=
    hS₁_closed.preimage ((inclIntToAll_isOpenEmbedding S).continuous.comp continuous_subtype_val)
  have hF₂_closed : IsClosed F₂ :=
    hU₃₄_open.isClosed_compl.preimage
      ((inclIntToAll_isOpenEmbedding S).continuous.comp continuous_subtype_val)
  have hF_union : F₁ ∪ F₂ = Set.univ := by
    ext b; simp only [Set.mem_union, Set.mem_univ, iff_true, F₁, F₂, Set.mem_ofPred_eq]
    by_cases h : inclIntToAll S b.1 ∈ U₃₄
    · left; rw [hS₁_eq]; rcases h with ⟨p, hp, heq⟩
      have hp' : (p.1 : ℝ) < 3 / 4 := hp
      exact ⟨p, hp'.le, heq⟩
    · exact Or.inr h
  have hF₂_ne_b0 : ∀ b ∈ F₂, inclIntToAll S b.1 ≠ b₀ := fun b hb heq => by
    apply hb
    rw [heq]; dsimp only [b₀]; rw [← hH_center]
    exact ⟨(ρ₁₂, 0), by norm_num [ρ₁₂], rfl⟩
  let Ψ : BReg S → ℂ := fun b =>
    if inclIntToAll S b.1 ∈ S₁ then g_col (inclIntToAll S b.1) else Φ (inclIntToAll S b.1)
  have hΨ_on_F₁ : ∀ b ∈ F₁, Ψ b = g_col (inclIntToAll S b.1) := fun b hb => by
    have hb' : inclIntToAll S b.1 ∈ S₁ := hb
    dsimp only [Ψ]; simp only [hb', ↓reduceIte]
  have hΨ_on_F₂ : ∀ b ∈ F₂, Ψ b = Φ (inclIntToAll S b.1) := fun b hb => by
    dsimp only [Ψ]
    split_ifs with hS
    · rw [hS₁_eq] at hS
      rcases hS with ⟨p, hp, heq⟩
      have hp' : (p.1 : ℝ) ≤ 3 / 4 := hp
      have hp34 : (p.1 : ℝ) = 3 / 4 := by
        apply le_antisymm hp'
        by_contra hlt
        exact hb ⟨p, lt_of_not_ge hlt, heq⟩
      have hp_eq : p.1 = ρ₃₄ := Subtype.ext hp34
      rw [← heq, hg_col_eq p.1 p.2 hp']
      congr 2; exact Prod.ext hp_eq.symm rfl
    · rfl
  have hΨ_cont : Continuous Ψ := by
    have hincl_cont : Continuous (fun b : BReg S => inclIntToAll S b.1) :=
      (inclIntToAll_isOpenEmbedding S).continuous.comp continuous_subtype_val
    have h1 : ContinuousOn Ψ F₁ :=
      (hg_col_cont.comp hincl_cont.continuousOn (fun _ hb => hb)).congr hΨ_on_F₁
    have h2 : ContinuousOn Ψ F₂ :=
      (hΦ_cont.comp hincl_cont.continuousOn (fun b hb => hF₂_ne_b0 b hb)).congr hΨ_on_F₂
    have hu := h1.union_of_isClosed h2 hF₁_closed hF₂_closed
    rwa [hF_union, continuousOn_univ] at hu
  have hΨ_norm : ∀ b : BReg S, ‖Ψ b‖ = 1 := fun b => by
    by_cases h : inclIntToAll S b.1 ∈ S₁
    · rw [hΨ_on_F₁ b h]
      rw [hS₁_eq] at h; rcases h with ⟨p, hp, heq⟩
      have hp' : (p.1 : ℝ) ≤ 3 / 4 := hp
      rw [← heq, hg_col_eq p.1 p.2 hp']
      exact hΦ_norm _ (hH34_ne_b0 p.2)
    · have hb2 : b ∈ F₂ := fun hU => h (by
        rw [hS₁_eq]; rcases hU with ⟨p, hp, heq⟩
        have hp' : (p.1 : ℝ) < 3 / 4 := hp
        exact ⟨p, hp'.le, heq⟩)
      rw [hΨ_on_F₂ b hb2]
      exact hΦ_norm _ (hF₂_ne_b0 b hb2)
  -- Step 3: Winding of `s ↦ Φ (H (3/4, s - 1/2))` is `0` by simple connectedness of `BReg S`!
  have h34_in_BReg : ∀ t : ℝ, ∃ b : BReg S, inclIntToAll S b.1 = H (ρ₃₄, t) := fun t => by
    obtain ⟨x, hx, heq⟩ := hH_int ρ₃₄ (by norm_num [ρ₃₄]) t
    exact ⟨⟨x, hx⟩, heq⟩
  let γ34_fun : unitInterval → BReg S := fun s => (h34_in_BReg ((s : ℝ) - 1 / 2)).choose
  have hγ34_spec : ∀ s : unitInterval, inclIntToAll S (γ34_fun s).1 = H (ρ₃₄, (s : ℝ) - 1 / 2) :=
    fun s => (h34_in_BReg ((s : ℝ) - 1 / 2)).choose_spec
  have hγ34_cont : Continuous γ34_fun := by
    have hincl_emb : Topology.IsEmbedding (fun b : BReg S => inclIntToAll S b.1) :=
      (inclIntToAll_isOpenEmbedding S).isEmbedding.comp Topology.IsEmbedding.subtypeVal
    rw [hincl_emb.continuous_iff]
    have heq : (fun b : BReg S => inclIntToAll S b.1) ∘ γ34_fun =
        fun s : unitInterval => H (ρ₃₄, (s : ℝ) - 1 / 2) := funext hγ34_spec
    rw [heq]
    exact hH_cont.comp (continuous_const.prodMk (continuous_subtype_val.sub continuous_const))
  have hγ34_loop : γ34_fun 1 = γ34_fun 0 := by
    apply Subtype.ext; apply (inclIntToAll_isOpenEmbedding S).injective
    rw [hγ34_spec 1, hγ34_spec 0]
    have : ((1 : unitInterval) : ℝ) - 1 / 2 = (((0 : unitInterval) : ℝ) - 1 / 2) + 1 := by norm_num
    rw [this, hH_per]
  let γ34 : Path (γ34_fun 0) (γ34_fun 0) :=
    { toFun := γ34_fun, continuous_toFun := hγ34_cont, source' := rfl, target' := hγ34_loop }
  have hΨ_γ34 : ∀ s : unitInterval, Ψ (γ34 s) = Φ (H (ρ₃₄, (s : ℝ) - 1 / 2)) := fun s => by
    have hmem : inclIntToAll S (γ34 s).1 ∈ S₁ := by
      change inclIntToAll S (γ34_fun s).1 ∈ S₁
      rw [hγ34_spec s, hS₁_eq]
      exact ⟨(ρ₃₄, (s : ℝ) - 1 / 2), show (ρ₃₄ : ℝ) ≤ 3 / 4 from le_rfl, rfl⟩
    rw [hΨ_on_F₁ (γ34 s) hmem]
    change g_col (inclIntToAll S (γ34_fun s).1) = _
    rw [hγ34_spec s, hg_col_eq ρ₃₄ _ le_rfl]
  -- Step 4: Choose small `ε ∈ (0, 1/8)` so `Φ ∘ H` on `p₀ + c_ε` stays `< 1` from `L (c_ε) / ‖...‖`!
  have hnorm_small : ∀ᶠ w : Plane in 𝓝 (0, 0),
      w ≠ (0, 0) → ‖planeToC (f w)‖ ≤ r_k ∧ f w ≠ (0, 0) ∧
        ‖(planeToC (f w) / (‖planeToC (f w)‖ : ℂ)) -
          (planeToC (L w) / (‖planeToC (L w)‖ : ℂ))‖ < 1 := by
    have hf_le : ∀ᶠ w : Plane in 𝓝 (0, 0), ‖planeToC (f w)‖ < r_k := by
      have hc : ContinuousAt (fun w : Plane => ‖planeToC (f w)‖) (0, 0) :=
        planeToC.continuous.norm.continuousAt.comp hfd.continuousAt
      exact hc.eventually (Iio_mem_nhds (by
        change ‖planeToC (f (0, 0))‖ < r_k
        rw [hf0, show planeToC (0, 0) = 0 from map_zero planeToC, norm_zero]; exact hrk_pos))
    have hf_ne : ∀ᶠ w : Plane in 𝓝[≠] (0, 0), f w ≠ (0, 0) := by
      have hlittle := hfd.isLittleO.bound (show (0 : ℝ) < ((‖(L.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹) / 2 by positivity)
      filter_upwards [nhdsWithin_le_nhds hlittle, self_mem_nhdsWithin] with w hw hw_ne h0
      have h00 : ((0 : ℝ), (0 : ℝ)) = (0 : Plane) := rfl
      rw [hf0, h0, h00, sub_zero, zero_sub, norm_neg, sub_zero] at hw
      have hbound : (‖(L.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹ * ‖w‖ ≤ ‖L w‖ := by
        have h1 : ‖w‖ = ‖L.symm (L w)‖ := by rw [L.symm_apply_apply]
        have h2 : ‖L.symm (L w)‖ ≤ ‖(L.symm : Plane →L[ℝ] Plane)‖ * ‖L w‖ :=
          (L.symm : Plane →L[ℝ] Plane).le_opNorm (L w)
        have h3 : ‖w‖ ≤ (‖(L.symm : Plane →L[ℝ] Plane)‖ + 1) * ‖L w‖ := by
          nlinarith [norm_nonneg (L w)]
        rwa [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖(L.symm : Plane →L[ℝ] Plane)‖ + 1)]
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hLw_eq : (L : Plane →L[ℝ] Plane) w = L w := rfl
      rw [hLw_eq] at hw
      have hinv_pos : 0 < (‖(L.symm : Plane →L[ℝ] Plane)‖ + 1)⁻¹ := by positivity
      nlinarith
    have hdip := Metric.tendsto_nhds.mp (dipole_cancel hf0 hfd) 1 one_pos
    rw [eventually_nhdsWithin_iff] at hf_ne hdip
    filter_upwards [hf_le, hf_ne, hdip] with w hle hne hd hw_ne
    have hfw_ne : f w ≠ (0, 0) := hne hw_ne
    have hLw_ne : L w ≠ (0, 0) := fun h => hw_ne (L.injective (h.trans (map_zero L).symm))
    have hLw_n : ‖planeToC (L w) / (‖planeToC (L w)‖ : ℂ)‖ = 1 := by
      have hcp := (planeToC_norm_pos hLw_ne).ne'
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hcp]
    refine ⟨hle.le, hfw_ne, ?_⟩
    have hdist : ‖(planeToC (f w) / (‖planeToC (f w)‖ : ℂ)) *
        star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)) - 1‖ < 1 := by
      simpa [dist_eq_norm] using hd hw_ne
    have hrewrite : (planeToC (f w) / (‖planeToC (f w)‖ : ℂ)) *
          star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)) - 1 =
        ((planeToC (f w) / (‖planeToC (f w)‖ : ℂ)) -
          (planeToC (L w) / (‖planeToC (L w)‖ : ℂ))) *
        star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)) := by
      have hmul1 : (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)) *
          star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', hLw_n]; simp
      calc _ = (planeToC (f w) / (‖planeToC (f w)‖ : ℂ)) *
              star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)) -
            (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)) *
              star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ)) := by rw [hmul1]
        _ = _ := by ring
    rw [hrewrite, norm_mul, norm_star, hLw_n, mul_one] at hdist
    exact hdist
  obtain ⟨δ_w, hδw_pos, hδw⟩ := Metric.eventually_nhds_iff.mp (hf_eq.and hnorm_small)
  let ε : ℝ := min (1 / 8) (δ_w / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδw_pos)
  have hε_lt8 : ε ≤ 1 / 8 := min_le_left _ _
  have hε_ltδ : ε < δ_w := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδw_pos)
  -- Helper: evaluate `Φ ∘ H` on the rectangle `[0, 3/4] × [-1/2, 1/2] \ {(1/2, 0)}`.
  let Rmap : ℝ × ℝ → BAll S := fun p =>
    H (⟨clamp01 p.1, clamp01_mem p.1⟩, p.2)
  have hRmap_cont : Continuous Rmap :=
    hH_cont.comp ((continuous_clamp01.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd)
  have hRmap_ne_b0 : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) (3 / 4) → p.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) →
      p ≠ (1 / 2, 0) → Rmap p ≠ b₀ := fun p hp1 hp2 hp_ne heq => by
    have hcl : clamp01 p.1 = p.1 := by
      dsimp only [clamp01]
      rw [min_eq_right (by linarith [hp1.2]), max_eq_right hp1.1]
    have hinj := hH_inj ⟨clamp01 p.1, clamp01_mem p.1⟩ ρ₁₂ p.2 0 (heq.trans hH_center.symm)
    have hx : p.1 = 1 / 2 := by
      have : clamp01 p.1 = 1 / 2 := congrArg Subtype.val hinj.1
      linarith
    obtain ⟨k, hk⟩ := hinj.2
    have hk0 : k = 0 := by
      have hk1 : (k : ℝ) = p.2 := by linarith
      have hge : (-1 : ℝ) < (k : ℝ) := by linarith [hp2.1]
      have hle : (k : ℝ) < 1 := by linarith [hp2.2]
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hge
      have h2 : k < 1 := by exact_mod_cast hle
      omega
    have hy : p.2 = 0 := by subst hk0; simpa using hk
    exact hp_ne (Prod.ext hx hy)
  -- Step 5: Apply `rect_puncture_winding_eq` on `[0, 3/4] × [-1/2, 1/2] \ {(1/2, 0)}`!
  let G : ℝ × ℝ → ℂ := fun p => Φ (Rmap p)
  have hG_cont : ContinuousOn G
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) (3 / 4) ∧ p.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ p ≠ (1 / 2, 0)} :=
    hΦ_cont.comp hRmap_cont.continuousOn fun p hp => hRmap_ne_b0 p hp.1 hp.2.1 hp.2.2
  have hG_norm : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) (3 / 4) → p.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) →
      p ≠ (1 / 2, 0) → ‖G p‖ = 1 := fun p h1 h2 hne => hΦ_norm _ (hRmap_ne_b0 p h1 h2 hne)
  -- Outer edges:
  -- 1. Left outer edge (`ρ = 0`): `G = 1`, constant lift `0`!
  have houtL_eq1 : ∀ s : unitInterval, G (0, (1 - 2 * (s : ℝ)) * (1 / 2)) = 1 := fun s => by
    dsimp only [G, Rmap]
    rw [show (⟨clamp01 0, clamp01_mem 0⟩ : unitInterval) = 0 by ext; simp [clamp01]]
    exact hΦ_out _ (hH_bdy _)
  -- 2. Right outer edge (`ρ = 3/4`): lift via `Ψ ∘ γ34`, winding change = `0`!
  have hR_edge_eq : ∀ s : unitInterval, G (3 / 4, (2 * (s : ℝ) - 1) * (1 / 2)) = Ψ (γ34 s) := fun s => by
    rw [hΨ_γ34 s]
    dsimp only [G, Rmap]
    have hcl : (⟨clamp01 (3 / 4 : ℝ), clamp01_mem (3 / 4)⟩ : unitInterval) = ρ₃₄ := by
      ext; simp [clamp01, ρ₃₄]; norm_num
    have hs : (2 * (s : ℝ) - 1) * (1 / 2) = (s : ℝ) - 1 / 2 := by ring
    rw [hcl, hs]
  obtain ⟨θoR, hθoR_c, hθoR_l⟩ := exists_unitInterval_angle_lift
    (hΨ_cont.comp γ34.continuous) (fun s => hΨ_norm (γ34 s))
  have hθoR_zero : θoR 1 - θoR 0 = 0 := by
    have hnull : Path.Homotopic γ34 (Path.refl (γ34_fun 0)) :=
      SimplyConnectedSpace.paths_homotopic γ34 (Path.refl (γ34_fun 0))
    have h0 := s1_winding_zero_of_nullhomotopic Ψ hΨ_cont hΨ_norm hnull θoR hθoR_c hθoR_l
    linarith
  -- 3. Bottom & Top outer edges: `G ((1 - s) * (3/4), 1/2) = G ((symm s) * (3/4), -1/2)` by `hH_per`!
  have hB_mem_rect : ∀ s : unitInterval,
      ((s : ℝ) * (3 / 4), -(1 / 2 : ℝ)) ∈
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) (3 / 4) ∧ p.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ p ≠ (1 / 2, 0)} := fun s =>
    ⟨⟨by linarith [s.2.1], by linarith [s.2.2]⟩, by norm_num, fun h => by
      have := congrArg Prod.snd h; norm_num at this⟩
  obtain ⟨θoB, hθoB_c, hθoB_l⟩ := exists_unitInterval_angle_lift
    (hG_cont.comp_continuous ((continuous_subtype_val.mul continuous_const).prodMk continuous_const) hB_mem_rect)
    (fun s => let h := hB_mem_rect s; hG_norm _ h.1 h.2.1 h.2.2)
  have houtT_eq : ∀ s : unitInterval,
      G ((1 - (s : ℝ)) * (3 / 4), 1 / 2) = G (((unitInterval.symm s : unitInterval) : ℝ) * (3 / 4), -(1 / 2)) := fun s => by
    dsimp only [G, Rmap, unitInterval.symm]
    conv_lhs => rw [show (1 / 2 : ℝ) = -(1 / 2 : ℝ) + 1 by norm_num, hH_per]
  -- 4. Inner circle `c_full`:
  let c_full : unitInterval → ℝ × ℝ := fun s =>
    (1 / 2 + ε * Real.cos (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4),
     ε * Real.sin (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4))
  have hc_full_cont : Continuous c_full :=
    (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)))).prodMk
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
  have hc_full_mem : ∀ s : unitInterval,
      c_full s ∈ {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) (3 / 4) ∧ p.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ p ≠ (1 / 2, 0)} := fun s => by
    have hc := Real.neg_one_le_cos (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)
    have hc' := Real.cos_le_one (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)
    have hs := Real.neg_one_le_sin (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)
    have hs' := Real.sin_le_one (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)
    refine ⟨⟨by dsimp only [c_full]; nlinarith, by dsimp only [c_full]; nlinarith⟩,
            ⟨by dsimp only [c_full]; nlinarith, by dsimp only [c_full]; nlinarith⟩, fun h0 => ?_⟩
    have h1 : ((c_full s).1 - 1 / 2) ^ 2 + (c_full s).2 ^ 2 = ε ^ 2 := by
      dsimp only [c_full]
      have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)
      nlinarith
    rw [h0] at h1; nlinarith [sq_pos_of_pos hε_pos]
  obtain ⟨θ_in, hθ_in_c, hθ_in_l⟩ := exists_unitInterval_angle_lift
    (hG_cont.comp_continuous hc_full_cont hc_full_mem)
    (fun s => let h := hc_full_mem s; hG_norm _ h.1 h.2.1 h.2.2)
  have hrect := rect_puncture_winding_eq (a := 3 / 4) (b := 1 / 2) (x₀ := 1 / 2) (ε := ε)
    (by norm_num) (by norm_num) (by norm_num) hε_pos
    (by linarith) (by linarith) (by linarith) G hG_cont hG_norm
    hθ_in_c hθoB_c hθoR_c (hθoB_c.comp unitInterval.continuous_symm)
    (continuous_const : Continuous (fun _ : unitInterval => (0 : ℝ)))
    hθ_in_l hθoB_l
    (fun s => (hR_edge_eq s).trans (hθoR_l s))
    (fun s => (houtT_eq s).trans (hθoB_l (unitInterval.symm s)))
    (fun s => by rw [houtL_eq1 s]; simp)
  have hsym0 : unitInterval.symm (0 : unitInterval) = 1 := by ext; norm_num [unitInterval.symm]
  have hsym1 : unitInterval.symm (1 : unitInterval) = 0 := by ext; norm_num [unitInterval.symm]
  simp only [Function.comp_apply, hsym0, hsym1] at hrect
  have hθ_in_zero : θ_in 1 - θ_in 0 = 0 := by linarith
  -- Step 6: Compare `G (c_full s)` with `planeToC (L (c_ε s)) / ‖...‖`, giving `θ_in 1 - θ_in 0 ≠ 0`!
  let c_ε : unitInterval → Plane := fun s =>
    (ε * Real.cos (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4),
     ε * Real.sin (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4))
  have hc_ε_cont : Continuous c_ε :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))).prodMk
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
  have hc_ε_ne : ∀ s : unitInterval, c_ε s ≠ (0, 0) := fun s h0 => by
    have h1 : (c_ε s).1 ^ 2 + (c_ε s).2 ^ 2 = ε ^ 2 := by
      dsimp only [c_ε]
      have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)
      nlinarith
    rw [h0] at h1; nlinarith [sq_pos_of_pos hε_pos]
  have hc_ε_dist : ∀ s : unitInterval, dist (c_ε s) (0, 0) < δ_w := fun s => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    have hc1 : |ε * Real.cos (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)| ≤ ε := by
      rw [abs_mul, abs_of_pos hε_pos]
      calc ε * |Real.cos _| ≤ ε * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hε_pos.le
        _ = ε := mul_one ε
    have hs1 : |ε * Real.sin (2 * Real.pi * (s : ℝ) - 3 * Real.pi / 4)| ≤ ε := by
      rw [abs_mul, abs_of_pos hε_pos]
      calc ε * |Real.sin _| ≤ ε * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hε_pos.le
        _ = ε := mul_one ε
    exact lt_of_le_of_lt (max_le hc1 hs1) hε_ltδ
  let gL : unitInterval → ℂ := fun s =>
    planeToC (L (c_ε s)) / (‖planeToC (L (c_ε s))‖ : ℂ)
  have hgL_cont : Continuous gL := by
    have h1 : Continuous (fun s : unitInterval => planeToC (L (c_ε s))) :=
      planeToC.continuous.comp (L.continuous.comp hc_ε_cont)
    exact h1.div (Complex.continuous_ofReal.comp h1.norm) fun s =>
      Complex.ofReal_ne_zero.mpr (planeToC_norm_pos
        (fun h0 => hc_ε_ne s (L.injective (h0.trans (map_zero L).symm)))).ne'
  have hgL_norm : ∀ s : unitInterval, ‖gL s‖ = 1 := fun s => by
    dsimp only [gL]
    have hne : planeToC (L (c_ε s)) ≠ 0 :=
      (planeToC_eq_zero_iff _).not.mpr fun h0 => hc_ε_ne s (L.injective (h0.trans (map_zero L).symm))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hne)]
  have hc_ε_loop : c_ε 1 = c_ε 0 := by
    dsimp only [c_ε]
    have h1 : 2 * Real.pi * ((1 : unitInterval) : ℝ) - 3 * Real.pi / 4 =
        (2 * Real.pi * ((0 : unitInterval) : ℝ) - 3 * Real.pi / 4) + 2 * Real.pi := by
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]; ring
    rw [h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hc_full_loop : c_full 1 = c_full 0 := by
    dsimp only [c_full]
    have h1 : 2 * Real.pi * ((1 : unitInterval) : ℝ) - 3 * Real.pi / 4 =
        (2 * Real.pi * ((0 : unitInterval) : ℝ) - 3 * Real.pi / 4) + 2 * Real.pi := by
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl]; ring
    rw [h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hclose : ∀ s : unitInterval, ‖G (c_full s) - gL s‖ < 1 := fun s => by
    obtain ⟨⟨hρ, hHeq⟩, hsm⟩ := hδw (hc_ε_dist s)
    obtain ⟨hfle, hfne, hdist⟩ := hsm (hc_ε_ne s)
    have hR_eq : Rmap (c_full s) = inclIntToAll S (qInt S (C₀.sliceMap (f (c_ε s)))) := by
      have hcl : (⟨clamp01 (c_full s).1, clamp01_mem (c_full s).1⟩ : unitInterval) =
          ⟨1 / 2 + (c_ε s).1, hρ⟩ := by
        ext; dsimp only [c_full, c_ε, clamp01]
        rw [min_eq_right hρ.2, max_eq_right hρ.1]
      dsimp only [Rmap]; rw [hcl]; exact hHeq
    dsimp only [G]
    rw [hR_eq, hΦ_near (f (c_ε s)) hfne hfle]
    exact hdist
  obtain ⟨θL, hθL_c, hθL_l⟩ := exists_unitInterval_angle_lift hgL_cont hgL_norm
  have hchg_eq : θ_in 1 - θ_in 0 = θL 1 - θL 0 :=
    winding_eq_of_norm_sub_lt_one
      (hG_cont.comp_continuous hc_full_cont hc_full_mem) hgL_cont
      (fun s => let h := hc_full_mem s; hG_norm _ h.1 h.2.1 h.2.2) hgL_norm
      (by change G (c_full 1) = G (c_full 0); rw [hc_full_loop])
      (by dsimp only [gL]; rw [hc_ε_loop])
      hclose hθ_in_c hθL_c hθ_in_l hθL_l
  have hchg_ne : θL 1 - θL 0 ≠ 0 := winding_circle_linear_equiv L hε_pos hθL_c hθL_l
  exact hchg_ne (hchg_eq.symm.trans hθ_in_zero)

end NoS1BoundaryCollar

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
