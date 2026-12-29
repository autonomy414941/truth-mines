module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KillingTranslation
public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseOperations
public import TruthMines.Results.SubextremalKerrHorizonGluing.LinearizedRicci

/-!
# Inverse metrics and curvature at resonance
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

/-! ## Nondegeneracy and inversion along a diagonal rescaling -/

section ScaledInverse

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {n : ℕ∞ω} {M : X → Mat}

lemma det_smooth (h : ∀ i j, ContDiffAt ℝ n (fun p => M p i j) x) :
    ContDiffAt ℝ n (fun p => (M p).det) x := by
  have he : (fun p => (M p).det) =
      fun p => ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        (M p (σ 0) 0 * M p (σ 1) 1 * M p (σ 2) 2 * M p (σ 3) 3) := by
    ext p
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    simp [Fin.prod_univ_four]
  rw [he]
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul ((((h _ _).mul (h _ _)).mul (h _ _)).mul (h _ _))

lemma inv_smooth (h : ∀ i j, ContDiffAt ℝ n (fun p => M p i j) x)
    (ha : (M x).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ n (fun p => (M p)⁻¹ i j) x := by
  have he : (fun p => (M p)⁻¹ i j) =
      fun p => ((M p).det)⁻¹ * ((M p).updateRow j (Pi.single i 1)).det := by
    ext p
    simp [Matrix.inv_def,Matrix.adjugate_apply]
  rw [he]
  refine ((det_smooth h).inv ha).mul (det_smooth ?_)
  intro a b
  by_cases hab : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

lemma scaled_inv {A B : Mat} (ha : A.det ≠ 0) (w : Fin 4 → ℝ) (t : ℝ)
    (hb : ∀ i j, B i j = Real.exp ((w i + w j)*t) * A i j) :
    B.det ≠ 0 ∧ ∀ i j, B⁻¹ i j = Real.exp (-(w i + w j)*t) * A⁻¹ i j := by
  let C : Mat := Matrix.of fun i j => Real.exp (-(w i + w j)*t) * A⁻¹ i j
  have he : B * C = 1 := by
    ext i j
    calc
      _ = Real.exp ((w i - w j)*t) * (A * A⁻¹) i j := by
        rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb i k]
        change _ * (Real.exp (-(w k+w j)*t) * A⁻¹ k j) = _
        have hh : Real.exp ((w i+w k)*t) * Real.exp (-(w k+w j)*t) =
            Real.exp ((w i-w j)*t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← hh]
        ring
      _ = _ := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)]
        by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  exact ⟨(Matrix.isUnit_det_of_right_inverse he).ne_zero,fun i j => by
    rw [Matrix.inv_eq_right_inv he]; rfl⟩

end ScaledInverse

/-! ## The inverse metric as a stationary germ -/

section PulseInverse

abbrev MatrixFamily := ℝ → Sym2Field4

structure Metric (κ μ : ℝ) (o : Vec4) (n : ℕ) (G : MatrixFamily)
    (g u : Sym2Field4) : Prop where
  field : ∀ i j, Pair κ μ o n (rate κ i + rate κ j) (fun x z => G x z i j)
    (fun z => g z i j) (fun z => u z i j)
  det : (g o).det ≠ 0

namespace Metric

variable {κ μ : ℝ} {o : Vec4} {n : ℕ} {G : MatrixFamily} {g u : Sym2Field4}

def response (κ μ : ℝ) (G : MatrixFamily) (z : Vec4) : Mat :=
  Matrix.of fun i j => moment κ (-(rate κ i + rate κ j)+μ)
    (fun x w => (G x w)⁻¹ i j) z

lemma nonsing (h : Metric κ μ o n G g u) :
    ∀ᶠ z in 𝓝 o, (g z).det ≠ 0 ∧ ∀ t ∈ spanT, (G 0 (boost κ t z)).det ≠ 0 ∧
      ∀ i j, (G 0 (boost κ t z))⁻¹ i j =
        Real.exp (-(rate κ i + rate κ j)*t) * (g z)⁻¹ i j := by
  have hb := eventually_all.mpr fun i => eventually_all.mpr fun j => (h.field i j).base
  have hc : ContinuousAt (fun z => (g z).det) o := by
    have h0 : (0 : ℝ) ∈ spanT := by norm_num [spanT,uIcc]
    apply (det_smooth (n := 1) ?_).continuousAt
    intro i j
    have hr := (h.field i j).reg 0 h0
    rw [boost_zero] at hr
    have hd : ContDiffAt ℝ 1 (fun z => G 0 z i j) o :=
      (hr.of_le (by simp)).comp o (contDiffAt_const.prodMk contDiffAt_id)
    exact hd.congr_of_eventuallyEq (h.field i j).base.at_zero.symm
  filter_upwards [hc.eventually_ne h.det,hb] with z hz hzb
  exact ⟨hz,fun t ht => scaled_inv hz (rate κ) t (fun i j => hzb i j t ht)⟩

lemma inverse_aux (h : Metric κ μ o n G g u) (i j : Fin 4) :
    Pair κ μ o n (-(rate κ i + rate κ j)) (fun x z => (G x z)⁻¹ i j)
      (fun z => (g z)⁻¹ i j) (fun z => response κ μ G z i j) := by
  refine ⟨fun t ht => ?_,h.nonsing.mono fun _ hz t ht => (hz.2 t ht).2 i j,.rfl⟩
  exact inv_smooth (M := fun p : ℝ × Vec4 => G p.1 p.2)
    (fun a b => (h.field a b).reg t ht)
    ((h.nonsing.self_of_nhds.2 t ht).1) i j

lemma inverse_identity (h : Metric κ μ o n G g u) (i j : Fin 4) :
    (fun z => (u z * (g z)⁻¹ + g z * response κ μ G z) i j) =ᶠ[𝓝 o] fun _ => 0 := by
  have hh := Pair.sum fun k =>
    (((h.field i k).mul (h.inverse_aux k j)).reindex
      (e := rate κ i - rate κ j) (by ring))
  have hr : ∀ᶠ z in 𝓝 o, ∀ a b, Regular κ z n (fun x w => G x w a b) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => (h.field a b).reg.near
  have he := hh.constant_along (by
    filter_upwards [h.nonsing,hr] with z hz hreg
    intro t ht
    have hd : ContinuousAt (fun x => (G x (boost κ t z)).det) 0 := by
      apply (det_smooth (n := 1) ?_).continuousAt
      intro a b
      have hs : ContDiffAt ℝ 1 (Function.uncurry (fun x w => G x w a b)) (0,boost κ t z) :=
        ((hreg a b) t ht).of_le (by simp)
      exact hs.comp (f := fun x : ℝ => (x,boost κ t z)) (0:ℝ)
        (contDiffAt_id.prodMk contDiffAt_const)
    filter_upwards [hd.eventually_ne (hz.2 t ht).1] with x hx
    change (G x (boost κ t z) * (G x (boost κ t z))⁻¹) i j =
      (G 0 (boost κ t z) * (G 0 (boost κ t z))⁻¹) i j
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hz.2 t ht).1)])
  simpa only [Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib] using he

lemma inverse (h : Metric κ μ o n G g u) (i j : Fin 4) :
    Pair κ μ o n (-(rate κ i + rate κ j)) (fun x z => (G x z)⁻¹ i j)
      (fun z => (g z)⁻¹ i j) (fun z => linInv4 g u z i j) := by
  refine (h.inverse_aux i j).congr .rfl ?_
  have he := eventually_all.mpr fun a => eventually_all.mpr fun b => h.inverse_identity a b
  filter_upwards [h.nonsing,he] with z hz hze
  have hm : u z * (g z)⁻¹ + g z * response κ μ G z = 0 := by
    ext a b
    exact hze a b
  have hv := congrArg ((g z)⁻¹ * ·) hm
  rw [mul_add,← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hz.1),one_mul,mul_zero] at hv
  have hh : response κ μ G z = linInv4 g u z := eq_neg_of_add_eq_zero_left
    (add_comm _ _ |>.trans hv)
  rw [hh]

end Metric

end PulseInverse

/-! ## The two resonance moments commute with linearization of curvature -/

namespace Metric

variable {κ μ : ℝ} {o : Vec4} {n : ℕ} {G : MatrixFamily} {g u : Sym2Field4}

lemma christoffelB (h : Metric κ μ o (n+1) G g u) (k i j : Fin 4) :
    Pair κ μ o n (rate κ i + rate κ j + rate κ k)
      (fun x z => christoffelB4 (G x) z k i j)
      (fun z => christoffelB4 g z k i j) (fun z => christoffelB4 u z k i j) := by
  have a := ((h.field j k).deriv i).reindex
    (e := rate κ i + rate κ j + rate κ k) (by ring)
  have b := ((h.field i k).deriv j).reindex
    (e := rate κ i + rate κ j + rate κ k) (by ring)
  exact (a.add b).sub ((h.field i j).deriv k)

lemma christoffel (h : Metric κ μ o (n+1) G g u) (l i j : Fin 4) :
    Pair κ μ o n (rate κ i + rate κ j - rate κ l)
      (fun x z => christoffel4 (G x) z l i j)
      (fun z => christoffel4 g z l i j) (fun z => linChristoffel4 g u z l i j) := by
  have hp (k : Fin 4) := (((h.inverse l k).lower (Nat.le_succ n)).mul
    (h.christoffelB k i j)).reindex (e := rate κ i + rate κ j - rate κ l) (by ring)
  apply ((Pair.sum hp).scale (1/2)).response
  intro z
  unfold linChristoffel4
  exact congrArg ((1/2:ℝ) * ·) (Finset.sum_congr rfl fun k _ => add_comm _ _)

lemma riemann (h : Metric κ μ o (n+2) G g u) (l k i j : Fin 4) :
    Pair κ μ o n (rate κ k + rate κ i + rate κ j - rate κ l)
      (fun x z => riemann4 (G x) z l k i j)
      (fun z => riemann4 g z l k i j) (fun z => linRiemann4 g u z l k i j) := by
  let d := rate κ k + rate κ i + rate κ j - rate κ l
  have ha := ((h.christoffel l j k).deriv i).reindex (e := d) (by dsimp [d]; ring)
  have hb := ((h.christoffel l i k).deriv j).reindex (e := d) (by dsimp [d]; ring)
  have c (a b e : Fin 4) := (h.christoffel a b e).lower (Nat.le_succ n)
  have p (a : Fin 4) :=
    (((c l i a).mul (c a j k)).reindex (e := d) (by dsimp [d]; ring)).sub
      (((c l j a).mul (c a i k)).reindex (e := d) (by dsimp [d]; ring))
  apply ((ha.sub hb).add (Pair.sum p)).response
  intro z
  unfold linRiemann4
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => (sub_add_eq_sub_sub _ _ _))

theorem ricci (h : Metric κ μ o (n+2) G g u) (i j : Fin 4) :
    Pair κ μ o n (rate κ i + rate κ j)
      (fun x z => ricci4 (G x) z i j)
      (fun z => ricci4 g z i j) (fun z => linRicci4 g u z i j) := by
  exact Pair.sum fun l => (h.riemann l i l j).reindex (by ring)

end Metric

end TruthMines.SubextremalKerrHorizonGluing.Pulse
