module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.GeodesicCarleman
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Critical-Point Jet Analysis and Local Multiplicity `≥ 2` for `dx = σ *_q dy`

Proves that at any interior critical point `z₀` of a smooth solution `(y, x)` of `dx = σ *_q dy`
(`σ = ±1`) for a smooth Riemannian metric `q` on an open `U ⊆ Plane`, either `(y, x)` is locally
constant near `z₀` (via `GeodesicCarleman.unique_continuation_of_infinite_vanishing`), or `z₀` is
an isolated critical point and every `w ≠ (y z₀, x z₀)` sufficiently close to `(y z₀, x z₀)` has
at least two distinct preimages in an arbitrarily small ball around `z₀`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Matrix Set Topology
open scoped ContDiff Matrix Real

open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## 1. Symmetry of `iteratedFDeriv`, Homogeneous Taylor Term, and Remainder Bound -/

/-- Directional derivative of the diagonal evaluation `v ↦ M (v, …, v)` of a continuous
`m`-multilinear map `M : (Fin m → Plane) → ℝ`. -/
private theorem hasDerivAt_multilinear_diag {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => Plane) ℝ) (v w : Plane) :
    HasDerivAt (fun s : ℝ => M (fun _ => v + s • w))
      (∑ i : Fin m, M (Function.update (fun _ => v) i w)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let g : ℝ → ℝ := fun s => ∑ i : Fin m,
    M (Function.update (fun j : Fin m => if j.1 < i.1 then v + s • w else v) i w)
  have hg_cont : Continuous g := by
    refine continuous_finsetSum Finset.univ fun i _ => M.cont.comp ?_
    refine continuous_pi fun j => ?_
    by_cases hji : j = i
    · subst hji; simpa [Function.update_self] using (continuous_const (y := w))
    · simp only [Function.update_of_ne hji]
      split_ifs
      · exact continuous_const.add (continuous_id.smul continuous_const)
      · exact continuous_const
  have hg0 : g 0 = ∑ i : Fin m, M (Function.update (fun _ => v) i w) := by
    simp only [g, zero_smul, add_zero, ite_self]
  have hslope : ∀ s : ℝ, s ≠ 0 →
      s⁻¹ • (M (fun _ => v + s • w) - M (fun _ => v)) = g s := by
    intro s hs
    have htele : ∀ n ≤ m,
        M (fun j : Fin m => if j.1 < n then v + s • w else v) - M (fun _ => v) =
        s * ∑ i : Fin m with i.1 < n,
          M (Function.update (fun j : Fin m => if j.1 < i.1 then v + s • w else v) i w) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hn_lt : n < m := hn
        let k : Fin m := ⟨n, hn_lt⟩
        have hstep :
            M (fun j : Fin m => if j.1 < n + 1 then v + s • w else v) -
            M (fun j : Fin m => if j.1 < n then v + s • w else v) =
            s * M (Function.update (fun j : Fin m => if j.1 < n then v + s • w else v) k w) := by
          let base : Fin m → Plane := fun j => if j.1 < n then v + s • w else v
          have hleft : (fun j : Fin m => if j.1 < n + 1 then v + s • w else v) =
              Function.update base k (v + s • w) := by
            funext j
            by_cases hjk : j = k
            · subst hjk; simp [k]
            · rw [Function.update_of_ne hjk]
              have hne : j.1 ≠ n := fun h => hjk (Fin.ext h)
              have hiff : j.1 < n + 1 ↔ j.1 < n := by omega
              simp [base, hiff]
          have hright : base = Function.update base k v := by
            funext j
            by_cases hjk : j = k
            · subst hjk; simp [base, k]
            · rw [Function.update_of_ne hjk]
          have hsub_eq : M (Function.update base k (v + s • w)) - M (Function.update base k v) =
              M (Function.update base k (s • w)) := by
            rw [← M.map_update_sub, show v + s • w - v = s • w by abel]
          calc M (fun j : Fin m => if j.1 < n + 1 then v + s • w else v) - M base
              = M (Function.update base k (v + s • w)) - M (Function.update base k v) := by
                rw [hleft, ← hright]
            _ = s * M (Function.update base k w) := by
                rw [hsub_eq, M.map_update_smul, smul_eq_mul]
        have hfilt : Finset.filter (fun i : Fin m => i.1 < n + 1) Finset.univ =
            insert k (Finset.filter (fun i : Fin m => i.1 < n) Finset.univ) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases hEq : i.1 = n
            · left; exact Fin.ext hEq
            · right; omega
          · rintro (rfl | h) <;> [simp [k]; omega]
        have hk_not : k ∉ Finset.filter (fun i : Fin m => i.1 < n) Finset.univ := by simp [k]
        rw [hfilt, Finset.sum_insert hk_not, mul_add]
        have := ih (Nat.le_of_succ_le hn)
        linarith
    have hfull := htele m le_rfl
    have h1 : (fun j : Fin m => if j.1 < m then v + s • w else v) = fun _ => v + s • w := by
      funext j; simp [j.isLt]
    have h2 : Finset.filter (fun i : Fin m => i.1 < m) Finset.univ = Finset.univ := by
      ext i; simp
    rw [h1, h2] at hfull
    rw [smul_eq_mul, hfull, inv_mul_cancel_left₀ hs]
  have htend : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) :=
    hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hg0] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simpa only [zero_add, zero_smul, add_zero] using (hslope s hs).symm

/-- For a `C^∞` function `f : Plane → ℝ` at `x`, inserting `w` at any slot of
`iteratedFDeriv ℝ (n + 1) f x` while setting all other slots to `v` gives the same value as
inserting `w` at the last slot. -/
private theorem iteratedFDeriv_update_eq_snoc :
    ∀ (n : ℕ) {f : Plane → ℝ} {x : Plane}, ContDiffAt ℝ ∞ f x →
    ∀ (v w : Plane) (i : Fin (n + 1)),
      iteratedFDeriv ℝ (n + 1) f x (Function.update (fun _ => v) i w) =
      iteratedFDeriv ℝ (n + 1) f x (Fin.snoc (fun _ => v) w)
  | 0, f, x, _, v, w, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    congr 1; funext j; have hj : j = 0 := Fin.eq_zero j; subst hj; simp [Fin.snoc]
  | n + 1, f, x, hf, v, w, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · congr 1; funext k
      refine Fin.lastCases ?_ (fun l => ?_) k
      · rw [Function.update_self, Fin.snoc_last]
      · rw [Function.update_of_ne (Fin.castSucc_ne_last l), Fin.snoc_castSucc]
    · have hupd_init : Fin.init (Function.update (fun _ : Fin (n + 2) => v) j.castSucc w) =
          Function.update (fun _ : Fin (n + 1) => v) j w := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [Fin.init]
        · have hne : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_injective _ h)
          simp [Fin.init, Function.update_of_ne hkj, Function.update_of_ne hne]
      have hupd_last : Function.update (fun _ : Fin (n + 2) => v) j.castSucc w (Fin.last (n + 1)) = v := by
        rw [Function.update_of_ne (Fin.castSucc_ne_last j).symm]
      have hpeel : ∀ (g : Plane → ℝ) (m : Fin (n + 2) → Plane),
          ContDiffAt ℝ ∞ g x →
          iteratedFDeriv ℝ (n + 2) g x m =
          iteratedFDeriv ℝ (n + 1) (fun z => fderiv ℝ g z (m (Fin.last (n + 1)))) x (Fin.init m) := by
        intro g m hg
        rw [iteratedFDeriv_succ_apply_right]
        have hcd : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (m := ∞) (by simp)
        have hcomp := (ContinuousLinearMap.apply ℝ ℝ (m (Fin.last (n + 1)))).iteratedFDeriv_comp_left
          hcd (i := n + 1) (by simp)
        have hval := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Plane) ℝ =>
          M (Fin.init m)) hcomp
        simpa [Function.comp_def] using hval.symm
      rw [hpeel f _ hf, hupd_init, hupd_last]
      have hf_v : ContDiffAt ℝ ∞ (fun z => fderiv ℝ f z v) x :=
        (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := v))
      rw [iteratedFDeriv_update_eq_snoc n hf_v v w j]
      -- Peel off the last slot `w` from `f_v` and use Schwarz symmetry `f'' z w v = f'' z v w`
      have hpeel2 : ∀ (u₁ u₂ : Plane),
          iteratedFDeriv ℝ (n + 1) (fun z => fderiv ℝ f z u₂) x (Fin.snoc (fun _ => v) u₁) =
          iteratedFDeriv ℝ n (fun z => fderiv ℝ (fderiv ℝ f) z u₁ u₂) x (fun _ => v) := by
        intro u₁ u₂
        rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
        have hcd_fu2 : ContDiffAt ℝ ∞ (fderiv ℝ (fun z => fderiv ℝ f z u₂)) x :=
          ((hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := u₂))).fderiv_right
            (m := ∞) (by simp)
        have hcomp := (ContinuousLinearMap.apply ℝ ℝ u₁).iteratedFDeriv_comp_left
          hcd_fu2 (i := n) (by simp)
        have hval := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) ℝ =>
          M (fun _ => v)) hcomp
        have hev : (fun z => fderiv ℝ (fun y => fderiv ℝ f y u₂) z u₁) =ᶠ[𝓝 x]
            fun z => fderiv ℝ (fderiv ℝ f) z u₁ u₂ := by
          filter_upwards [((hf.fderiv_right (m := ∞) (by simp)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hz
          have hdz := hz.differentiableAt (by simp)
          have hd := ((ContinuousLinearMap.apply ℝ ℝ u₂).hasFDerivAt.comp z hdz.hasFDerivAt).fderiv
          change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u₂) ∘ (fderiv ℝ f)) z u₁ = _
          rw [hd]; rfl
        have h1 : iteratedFDeriv ℝ n (fderiv ℝ (fun z => fderiv ℝ f z u₂)) x (fun _ => v) u₁ =
            iteratedFDeriv ℝ n (fun z => fderiv ℝ (fun y => fderiv ℝ f y u₂) z u₁) x (fun _ => v) := by
          simpa [Function.comp_def] using hval.symm
        rw [h1, (hev.iteratedFDeriv ℝ n).eq_of_nhds]
      rw [hpeel2 w v]
      have hsym_ev : (fun z => fderiv ℝ (fderiv ℝ f) z w v) =ᶠ[𝓝 x]
          fun z => fderiv ℝ (fderiv ℝ f) z v w := by
        filter_upwards [(hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hz
        exact (hz.isSymmSndFDerivAt (by simp)).eq w v
      rw [(hsym_ev.iteratedFDeriv ℝ n).eq_of_nhds, ← hpeel2 v w]
      have hlast_eq : Fin.snoc (α := fun _ => Plane) (fun _ : Fin (n + 1) => v) w (Fin.last (n + 1)) = w :=
        Fin.snoc_last _ _
      have hinit_eq : Fin.init (Fin.snoc (α := fun _ => Plane) (fun _ : Fin (n + 1) => v) w) = fun _ => v :=
        Fin.init_snoc _ _
      rw [hpeel f (Fin.snoc (fun _ => v) w) hf, hlast_eq, hinit_eq]
      congr 1
      funext k
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]

/-- Degree-`n` homogeneous Taylor term of `f : Plane → ℝ` at `0`. -/
def taylorTerm (n : ℕ) (f : Plane → ℝ) (v : Plane) : ℝ :=
  (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n f 0 (fun _ => v)

private theorem contDiff_taylorTerm (n : ℕ) (f : Plane → ℝ) :
    ContDiff ℝ ∞ (taylorTerm n f) := by
  unfold taylorTerm
  let diag : Plane →L[ℝ] (Fin n → Plane) :=
    ContinuousLinearMap.pi fun _ : Fin n => ContinuousLinearMap.id ℝ Plane
  exact contDiff_const.mul ((iteratedFDeriv ℝ n f 0).contDiff.comp diag.contDiff)

private theorem taylorTerm_smul (n : ℕ) (f : Plane → ℝ) (t : ℝ) (v : Plane) :
    taylorTerm n f (t • v) = t ^ n * taylorTerm n f v := by
  simp only [taylorTerm]
  have h1 : (fun _ : Fin n => t • v) = fun i : Fin n => (fun _ : Fin n => t) i • v := rfl
  rw [h1, (iteratedFDeriv ℝ n f 0).map_smul_univ]
  simp [Finset.prod_const, smul_eq_mul]
  ring

private theorem taylorTerm_zero_of_pos {n : ℕ} (hn : 0 < n) (f : Plane → ℝ) :
    taylorTerm n f 0 = 0 := by
  have h := taylorTerm_smul n f 0 0
  rw [zero_smul, zero_pow hn.ne', zero_mul] at h
  exact h

/-- Differentiating `taylorTerm (n + 1) f` in coordinate direction `a` yields `taylorTerm n (∂_a f)`. -/
private theorem partialP_taylorTerm_succ (n : ℕ) {f : Plane → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (a : Fin 2) (v : Plane) :
    WeylMap.partialP a (taylorTerm (n + 1) f) v = taylorTerm n (WeylMap.partialP a f) v := by
  have hdiag := (hasDerivAt_multilinear_diag (iteratedFDeriv ℝ (n + 1) f 0) v (planeBasis a)).const_mul
    (((n + 1).factorial : ℝ)⁻¹)
  have htd : DifferentiableAt ℝ (taylorTerm (n + 1) f) v :=
    (contDiff_taylorTerm (n + 1) f).differentiable (by simp) v
  have hline : HasDerivAt (fun s : ℝ => v + s • planeBasis a) (planeBasis a) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (planeBasis a)).const_add v
  have hcomp : HasDerivAt (fun s : ℝ => taylorTerm (n + 1) f (v + s • planeBasis a))
      (WeylMap.partialP a (taylorTerm (n + 1) f) v) 0 := by
    have htd' : HasFDerivAt (taylorTerm (n + 1) f) (fderiv ℝ (taylorTerm (n + 1) f) v)
        (v + (0 : ℝ) • planeBasis a) := by simpa using htd.hasFDerivAt
    have h1 := htd'.comp_hasDerivAt 0 hline
    have h2 : fderiv ℝ (taylorTerm (n + 1) f) v (planeBasis a) =
        WeylMap.partialP a (taylorTerm (n + 1) f) v := by
      fin_cases a <;> rfl
    rwa [h2] at h1
  have huniq := hcomp.unique hdiag
  rw [huniq]
  have hsum : (∑ i : Fin (n + 1), iteratedFDeriv ℝ (n + 1) f 0 (Function.update (fun _ => v) i (planeBasis a))) =
      ((n + 1 : ℕ) : ℝ) * iteratedFDeriv ℝ (n + 1) f 0 (Fin.snoc (fun _ => v) (planeBasis a)) := by
    have hcongr : ∀ i : Fin (n + 1),
        iteratedFDeriv ℝ (n + 1) f 0 (Function.update (fun _ => v) i (planeBasis a)) =
        iteratedFDeriv ℝ (n + 1) f 0 (Fin.snoc (fun _ => v) (planeBasis a)) :=
      fun i => iteratedFDeriv_update_eq_snoc n hf v (planeBasis a) i
    simp_rw [hcongr]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hconn : iteratedFDeriv ℝ (n + 1) f 0 (Fin.snoc (fun _ => v) (planeBasis a)) =
      iteratedFDeriv ℝ n (WeylMap.partialP a f) 0 (fun _ => v) := by
    rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
    have hcd : ContDiffAt ℝ ∞ (fderiv ℝ f) 0 := hf.fderiv_right (m := ∞) (by simp)
    have hcomp2 := (ContinuousLinearMap.apply ℝ ℝ (planeBasis a)).iteratedFDeriv_comp_left
      hcd (i := n) (by simp)
    have hval := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) ℝ =>
      M (fun _ => v)) hcomp2
    have hfun : ((ContinuousLinearMap.apply ℝ ℝ (planeBasis a)) ∘ fderiv ℝ f) = WeylMap.partialP a f := by
      funext z; fin_cases a <;> rfl
    rw [hfun] at hval
    simpa [Function.comp_def] using hval.symm
  rw [hconn]
  simp only [taylorTerm, Nat.factorial_succ, Nat.cast_mul]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hne]

/-- `iteratedFDeriv ℝ j g 0 = 0` for all `j < n + 1` follows from `g 0 = 0` and
`iteratedFDeriv ℝ j (∂_a g) 0 = 0` for all `j < n`. -/
private theorem iteratedFDeriv_eq_zero_of_partials {g : Plane → ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (n : ℕ) (h0 : g 0 = 0)
    (hpart : ∀ a : Fin 2, ∀ j < n, iteratedFDeriv ℝ j (WeylMap.partialP a g) 0 = 0) :
    ∀ j < n + 1, iteratedFDeriv ℝ j g 0 = 0 := by
  intro j hj
  cases j with
  | zero =>
    ext m; simp [iteratedFDeriv_zero_apply, h0]
  | succ k =>
    have hk : k < n := Nat.lt_of_succ_lt_succ hj
    have hev_fd : fderiv ℝ g =ᶠ[𝓝 (0 : Plane)]
        fun v => (WeylMap.partialP 0 g v) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                 (WeylMap.partialP 1 g v) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      filter_upwards [Filter.univ_mem] with v _
      apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
      have hs : (u₁, u₂) = u₁ • planeBasis 0 + u₂ • planeBasis 1 := by ext <;> simp [planeBasis]
      conv_lhs => rw [hs]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [WeylMap.partialP, planeBasis, dir, Matrix.cons_val_zero, Matrix.cons_val_one,
        _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    have hsm : ∀ a : Fin 2, ContDiffAt ℝ ∞ (WeylMap.partialP a g) 0 := by
      intro a
      have h1 := (hg.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := planeBasis a))
      refine h1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
      funext z; fin_cases a <;> rfl
    have hsm0 : ContDiffAt ℝ k (fun v => (WeylMap.partialP 0 g v) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
      ((hsm 0).smul contDiffAt_const).of_le (by simp)
    have hsm1 : ContDiffAt ℝ k (fun v => (WeylMap.partialP 1 g v) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      ((hsm 1).smul contDiffAt_const).of_le (by simp)
    have hlin0 : iteratedFDeriv ℝ k (fun v => (WeylMap.partialP 0 g v) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 = 0 := by
      let L0 : ℝ →L[ℝ] (Plane →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
      have heq : (fun v => (WeylMap.partialP 0 g v) • ContinuousLinearMap.fst ℝ ℝ ℝ) = L0 ∘ WeylMap.partialP 0 g := rfl
      rw [heq, L0.iteratedFDeriv_comp_left (hsm 0) (by simp), hpart 0 k hk]
      apply ContinuousMultilinearMap.ext; intro m; simp
    have hlin1 : iteratedFDeriv ℝ k (fun v => (WeylMap.partialP 1 g v) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 = 0 := by
      let L1 : ℝ →L[ℝ] (Plane →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
      have heq : (fun v => (WeylMap.partialP 1 g v) • ContinuousLinearMap.snd ℝ ℝ ℝ) = L1 ∘ WeylMap.partialP 1 g := rfl
      rw [heq, L1.iteratedFDeriv_comp_left (hsm 1) (by simp), hpart 1 k hk]
      apply ContinuousMultilinearMap.ext; intro m; simp
    have hfd_k : iteratedFDeriv ℝ k (fderiv ℝ g) 0 = 0 := by
      rw [(hev_fd.iteratedFDeriv ℝ k).eq_of_nhds]
      change iteratedFDeriv ℝ k
        ((fun v => (WeylMap.partialP 0 g v) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
         (fun v => (WeylMap.partialP 1 g v) • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 = 0
      rw [iteratedFDeriv_add_apply hsm0 hsm1, hlin0, hlin1, add_zero]
    ext m
    rw [iteratedFDeriv_succ_apply_right, hfd_k]; rfl

/-- If `f` vanishes to order `< k` at `0`, then `f - taylorTerm k f` vanishes through order `k` at `0`. -/
private theorem iteratedFDeriv_sub_taylorTerm_eq_zero :
    ∀ (k : ℕ) {f : Plane → ℝ}, ContDiffAt ℝ ∞ f 0 →
    (∀ j < k, iteratedFDeriv ℝ j f 0 = 0) →
    ∀ j ≤ k, iteratedFDeriv ℝ j (fun v => f v - taylorTerm k f v) 0 = 0
  | 0, f, _, _, j, hj => by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    ext m; simp [iteratedFDeriv_zero_apply, taylorTerm]
  | k + 1, f, hf, hvan, j, hj => by
    have h0 : f 0 - taylorTerm (k + 1) f 0 = 0 := by
      have hf0 : f 0 = 0 := by
        have := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Plane) ℝ => M Fin.elim0)
          (hvan 0 (Nat.zero_lt_succ k))
        simpa [iteratedFDeriv_zero_apply] using this
      rw [hf0, taylorTerm_zero_of_pos (Nat.zero_lt_succ k) f, sub_self]
    have hsub_sm : ContDiffAt ℝ ∞ (fun v => f v - taylorTerm (k + 1) f v) 0 :=
      hf.sub (contDiff_taylorTerm (k + 1) f).contDiffAt
    refine iteratedFDeriv_eq_zero_of_partials hsub_sm (k + 1) h0 (fun a i hi => ?_) j (Nat.lt_succ_of_le hj)
    have hpa_sm : ContDiffAt ℝ ∞ (WeylMap.partialP a f) 0 := by
      have h1 := (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := planeBasis a))
      refine h1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
      funext z; fin_cases a <;> rfl
    have hpa_van : ∀ m < k, iteratedFDeriv ℝ m (WeylMap.partialP a f) 0 = 0 := by
      intro m hm
      have hcd : ContDiffAt ℝ ∞ (fderiv ℝ f) 0 := hf.fderiv_right (m := ∞) (by simp)
      have hfun : WeylMap.partialP a f = (ContinuousLinearMap.apply ℝ ℝ (planeBasis a)) ∘ (fderiv ℝ f) := by
        funext z; fin_cases a <;> rfl
      rw [hfun, (ContinuousLinearMap.apply ℝ ℝ (planeBasis a)).iteratedFDeriv_comp_left hcd (by simp)]
      ext v
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, _root_.zero_apply]
      have hconn : iteratedFDeriv ℝ m (fderiv ℝ f) 0 v (planeBasis a) =
          iteratedFDeriv ℝ (m + 1) f 0 (Fin.snoc v (planeBasis a)) := by
        rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
      rw [hconn, hvan (m + 1) (Nat.succ_lt_succ hm)]; rfl
    have hev_pa : WeylMap.partialP a (fun v => f v - taylorTerm (k + 1) f v) =ᶠ[𝓝 (0 : Plane)]
        fun v => WeylMap.partialP a f v - taylorTerm k (WeylMap.partialP a f) v := by
      filter_upwards [(hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with v hv
      have hd1 := hv.differentiableAt (by simp)
      have hd2 := (contDiff_taylorTerm (k + 1) f).differentiable (by simp) v
      have hsub_fd : fderiv ℝ (fun z => f z - taylorTerm (k + 1) f z) v (planeBasis a) =
          fderiv ℝ f v (planeBasis a) - fderiv ℝ (taylorTerm (k + 1) f) v (planeBasis a) := by
        rw [(hd1.hasFDerivAt.fun_sub hd2.hasFDerivAt).fderiv, _root_.sub_apply]
      have hpa_eq : WeylMap.partialP a (fun z => f z - taylorTerm (k + 1) f z) v =
          WeylMap.partialP a f v - WeylMap.partialP a (taylorTerm (k + 1) f) v := by
        fin_cases a <;> exact hsub_fd
      rw [hpa_eq, partialP_taylorTerm_succ k hf a v]
    rw [(hev_pa.iteratedFDeriv ℝ i).eq_of_nhds]
    exact iteratedFDeriv_sub_taylorTerm_eq_zero k hpa_sm hpa_van i (Nat.lt_succ_iff.mp hi)

/-- If `taylorTerm k f = 0` everywhere and `f` vanishes to order `< k` at `0`, then
`iteratedFDeriv ℝ k f 0 = 0`. -/
private theorem iteratedFDeriv_eq_zero_of_taylorTerm_zero {k : ℕ} {f : Plane → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hvan : ∀ j < k, iteratedFDeriv ℝ j f 0 = 0)
    (ht : ∀ v : Plane, taylorTerm k f v = 0) :
    iteratedFDeriv ℝ k f 0 = 0 := by
  have h1 := iteratedFDeriv_sub_taylorTerm_eq_zero k hf hvan k le_rfl
  have heq : (fun v => f v - taylorTerm k f v) = f := by funext v; simp [ht v]
  rwa [heq] at h1

/-- Finite-order vanishing `∀ j < N, iteratedFDeriv ℝ j f 0 = 0` implies `|f v| ≤ C * ‖v‖^N`
on `Metric.closedBall 0 r₁`. -/
private theorem norm_pow_bound_of_vanishing_order {f : Plane → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf_sm : ContDiffOn ℝ ∞ f (Metric.ball 0 r₀))
    (N : ℕ) (hvan : ∀ j < N, iteratedFDeriv ℝ j f 0 = 0)
    {r₁ : ℝ} (_hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Metric.closedBall (0 : Plane) r₁, |f v| ≤ C * ‖v‖ ^ N := by
  induction N generalizing f with
  | zero =>
    have hcomp : IsCompact (Metric.closedBall (0 : Plane) r₁) := isCompact_closedBall 0 r₁
    have hcont : ContinuousOn (fun v => |f v|) (Metric.closedBall (0 : Plane) r₁) :=
      (hf_sm.mono (Metric.closedBall_subset_ball hr₁_lt)).continuousOn.abs
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
    refine ⟨max C 0, le_max_right _ _, fun v hv => ?_⟩
    have h1 := hC v hv
    simp only [Real.norm_eq_abs, abs_abs] at h1
    rw [pow_zero, mul_one]
    exact h1.trans (le_max_left C 0)
  | succ n ih =>
    have hpart_sm : ∀ a : Fin 2, ContDiffOn ℝ ∞ (WeylMap.partialP a f) (Metric.ball 0 r₀) := by
      intro a z hz
      have hfd := (hf_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
      have hcomp := hfd.clm_apply (contDiffAt_const (c := planeBasis a))
      refine hcomp.contDiffWithinAt.congr (fun w _ => ?_) ?_ <;> (fin_cases a <;> rfl)
    have hpart_van : ∀ a : Fin 2, ∀ j < n, iteratedFDeriv ℝ j (WeylMap.partialP a f) 0 = 0 := by
      intro a j hj
      have heq_f : WeylMap.partialP a f = (ContinuousLinearMap.apply ℝ ℝ (planeBasis a)) ∘ (fderiv ℝ f) := by
        funext w; fin_cases a <;> rfl
      rw [heq_f]
      have hcd_fd : ContDiffAt ℝ j (fderiv ℝ f) 0 :=
        ((hf_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).fderiv_right (m := ∞)
          (by simp)).of_le (by simp)
      rw [(ContinuousLinearMap.apply ℝ ℝ (planeBasis a)).iteratedFDeriv_comp_left hcd_fd le_rfl]
      ext m
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, _root_.zero_apply]
      have hconn : iteratedFDeriv ℝ j (fderiv ℝ f) 0 m (planeBasis a) =
          iteratedFDeriv ℝ (j + 1) f 0 (Fin.snoc m (planeBasis a)) := by
        rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
      rw [hconn, hvan (j + 1) (Nat.succ_lt_succ hj)]; rfl
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := ih (hpart_sm 0) (hpart_van 0)
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih (hpart_sm 1) (hpart_van 1)
    have hf0 : f 0 = 0 := by
      have := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Plane) ℝ => M Fin.elim0)
        (hvan 0 (Nat.zero_lt_succ n))
      simpa [iteratedFDeriv_zero_apply] using this
    refine ⟨C₀ + C₁, add_nonneg hC₀_nn hC₁_nn, fun v hv => ?_⟩
    let g : ℝ → ℝ := fun t => f (t • v)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (v.1 * WeylMap.partialP 0 f (t • v) + v.2 * WeylMap.partialP 1 f (t • v)) t := by
      intro t ht
      have hmem : t • v ∈ Metric.ball (0 : Plane) r₀ := by
        have h1 : ‖t • v‖ ≤ r₁ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          have hv_le : ‖v‖ ≤ r₁ := by simpa using hv
          nlinarith [ht.2, norm_nonneg v]
        simpa using lt_of_le_of_lt h1 hr₁_lt
      have hdf : DifferentiableAt ℝ f (t • v) :=
        (hf_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
      have hline : HasDerivAt (fun s : ℝ => s • v) v t := by
        simpa using (hasDerivAt_id' t).smul_const v
      have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t hline
      have hsplit : v = v.1 • planeBasis 0 + v.2 • planeBasis 1 := by ext <;> simp [planeBasis]
      have heval : fderiv ℝ f (t • v) v =
          v.1 * WeylMap.partialP 0 f (t • v) + v.2 * WeylMap.partialP 1 f (t • v) := by
        nth_rw 2 [hsplit]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
      rwa [heval] at hcomp
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g zero_lt_one
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    have hderiv_c : deriv g c =
        v.1 * WeylMap.partialP 0 f (c • v) + v.2 * WeylMap.partialP 1 f (c • v) :=
      (hg_deriv c ⟨hc.1.le, hc.2.le⟩).deriv
    have hfv : f v = deriv g c := by
      have : g 1 - g 0 = f v := by simp [g, hf0]
      linarith
    have hc_mem : c • v ∈ Metric.closedBall (0 : Plane) r₁ := by
      have h1 : ‖c • v‖ ≤ r₁ := by
        rw [norm_smul, Real.norm_of_nonneg hc.1.le]
        have hv_le : ‖v‖ ≤ r₁ := by simpa using hv
        nlinarith [hc.2.le, norm_nonneg v]
      simpa using h1
    have hnorm_cv : ‖c • v‖ ^ n ≤ ‖v‖ ^ n := by
      rw [norm_smul, Real.norm_of_nonneg hc.1.le]
      exact pow_le_pow_left₀ (mul_nonneg hc.1.le (norm_nonneg v))
        (by nlinarith [hc.2.le, norm_nonneg v]) n
    have hv1 : |v.1| ≤ ‖v‖ := by
      have := norm_fst_le v; simpa [Real.norm_eq_abs] using this
    have hv2 : |v.2| ≤ ‖v‖ := by
      have := norm_snd_le v; simpa [Real.norm_eq_abs] using this
    rw [hfv, hderiv_c]
    calc |v.1 * WeylMap.partialP 0 f (c • v) + v.2 * WeylMap.partialP 1 f (c • v)|
        ≤ |v.1| * |WeylMap.partialP 0 f (c • v)| + |v.2| * |WeylMap.partialP 1 f (c • v)| := by
          simpa [abs_mul] using
            abs_add_le (v.1 * WeylMap.partialP 0 f (c • v)) (v.2 * WeylMap.partialP 1 f (c • v))
      _ ≤ ‖v‖ * (C₀ * ‖c • v‖ ^ n) + ‖v‖ * (C₁ * ‖c • v‖ ^ n) := by
          gcongr
          · exact hC₀ _ hc_mem
          · exact hC₁ _ hc_mem
      _ ≤ ‖v‖ * (C₀ * ‖v‖ ^ n) + ‖v‖ * (C₁ * ‖v‖ ^ n) := by gcongr
      _ = (C₀ + C₁) * ‖v‖ ^ (n + 1) := by rw [pow_succ]; ring

/-! ## 2. Polar Representation of Homogeneous Harmonic Conjugates -/

/-- Any nonzero smooth homogeneous degree-`k` pair `(P, Q)` satisfying the flat Cauchy–Riemann
equations `∂_0 Q = -∂_1 P`, `∂_1 Q = ∂_0 P` has the exact polar form
`Q (r cos θ, r sin θ) = c * r^k * cos (k θ - φ₀)`, `P (r cos θ, r sin θ) = -c * r^k * sin (k θ - φ₀)`
with `c > 0`. -/
private theorem homogeneous_cauchy_riemann_polar {k : ℕ} (hk : 2 ≤ k)
    {P Q : Plane → ℝ}
    (hP_sm : ContDiff ℝ ∞ P) (hQ_sm : ContDiff ℝ ∞ Q)
    (hP_hom : ∀ (t : ℝ) (v : Plane), P (t • v) = t ^ k * P v)
    (hQ_hom : ∀ (t : ℝ) (v : Plane), Q (t • v) = t ^ k * Q v)
    (hCR0 : ∀ v : Plane, WeylMap.partialP 0 Q v = -WeylMap.partialP 1 P v)
    (hCR1 : ∀ v : Plane, WeylMap.partialP 1 Q v = WeylMap.partialP 0 P v)
    (hne : (∃ v, P v ≠ 0) ∨ (∃ v, Q v ≠ 0)) :
    ∃ (c_amp : ℝ) (φ₀ : ℝ), 0 < c_amp ∧
      ∀ (r : ℝ) (θ : ℝ), 0 ≤ r →
        Q (r * Real.cos θ, r * Real.sin θ) = c_amp * r ^ k * Real.cos (k * θ - φ₀) ∧
        P (r * Real.cos θ, r * Real.sin θ) = -c_amp * r ^ k * Real.sin (k * θ - φ₀) := by
  have heuler : ∀ {f : Plane → ℝ}, ContDiff ℝ ∞ f → (∀ t v, f (t • v) = t ^ k * f v) →
      ∀ v : Plane, v.1 * WeylMap.partialP 0 f v + v.2 * WeylMap.partialP 1 f v = k * f v := by
    intro f hf hhom v
    have h1 : HasDerivAt (fun t : ℝ => t ^ k * f v) ((k : ℝ) * (1 : ℝ) ^ (k - 1) * f v) 1 :=
      (hasDerivAt_pow k (1 : ℝ)).mul_const (f v)
    have h2 : HasDerivAt (fun t : ℝ => f (t • v))
        (v.1 * WeylMap.partialP 0 f v + v.2 * WeylMap.partialP 1 f v) 1 := by
      have hdf := (hf.differentiable (by simp) v).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => t • v) v 1 := by
        simpa using (hasDerivAt_id' (1 : ℝ)).smul_const v
      have hcomp := (by simpa using hdf : HasFDerivAt f (fderiv ℝ f v) ((1 : ℝ) • v)).comp_hasDerivAt 1 hline
      have hs : v = v.1 • planeBasis 0 + v.2 • planeBasis 1 := by ext <;> simp [planeBasis]
      have heval : fderiv ℝ f v v = v.1 * WeylMap.partialP 0 f v + v.2 * WeylMap.partialP 1 f v := by
        nth_rw 2 [hs]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
      rwa [heval] at hcomp
    have hfun : (fun t : ℝ => f (t • v)) = fun t => t ^ k * f v := funext fun t => hhom t v
    rw [hfun] at h2
    have huniq := h2.unique h1
    simpa using huniq
  let u : ℝ → ℝ := fun θ => Q (Real.cos θ, Real.sin θ)
  let w : ℝ → ℝ := fun θ => P (Real.cos θ, Real.sin θ)
  have hu_d : ∀ θ : ℝ, HasDerivAt u (k * w θ) θ := by
    intro θ
    have hdQ := (hQ_sm.differentiable (by simp) (Real.cos θ, Real.sin θ)).hasFDerivAt
    have hcir : HasDerivAt (fun s => (Real.cos s, Real.sin s)) (-Real.sin θ, Real.cos θ) θ :=
      hasDerivAt_prodMk (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)
    have hcomp := hdQ.comp_hasDerivAt θ hcir
    have hs : (-Real.sin θ, Real.cos θ) =
        (-Real.sin θ) • planeBasis 0 + (Real.cos θ) • planeBasis 1 := by ext <;> simp [planeBasis]
    rw [hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hcomp
    have heq : (-Real.sin θ) * fderiv ℝ Q (Real.cos θ, Real.sin θ) (planeBasis 0) +
        Real.cos θ * fderiv ℝ Q (Real.cos θ, Real.sin θ) (planeBasis 1) = k * w θ := by
      have h0 : fderiv ℝ Q (Real.cos θ, Real.sin θ) (planeBasis 0) =
          -WeylMap.partialP 1 P (Real.cos θ, Real.sin θ) := hCR0 _
      have h1 : fderiv ℝ Q (Real.cos θ, Real.sin θ) (planeBasis 1) =
          WeylMap.partialP 0 P (Real.cos θ, Real.sin θ) := hCR1 _
      rw [h0, h1]
      have he := heuler hP_sm hP_hom (Real.cos θ, Real.sin θ)
      dsimp only [w] at *; linarith
    rwa [heq] at hcomp
  have hw_d : ∀ θ : ℝ, HasDerivAt w (-(k * u θ)) θ := by
    intro θ
    have hdP := (hP_sm.differentiable (by simp) (Real.cos θ, Real.sin θ)).hasFDerivAt
    have hcir : HasDerivAt (fun s => (Real.cos s, Real.sin s)) (-Real.sin θ, Real.cos θ) θ :=
      hasDerivAt_prodMk (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)
    have hcomp := hdP.comp_hasDerivAt θ hcir
    have hs : (-Real.sin θ, Real.cos θ) =
        (-Real.sin θ) • planeBasis 0 + (Real.cos θ) • planeBasis 1 := by ext <;> simp [planeBasis]
    rw [hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hcomp
    have heq : (-Real.sin θ) * fderiv ℝ P (Real.cos θ, Real.sin θ) (planeBasis 0) +
        Real.cos θ * fderiv ℝ P (Real.cos θ, Real.sin θ) (planeBasis 1) = -(k * u θ) := by
      have h0 : fderiv ℝ P (Real.cos θ, Real.sin θ) (planeBasis 0) =
          WeylMap.partialP 1 Q (Real.cos θ, Real.sin θ) := (hCR1 _).symm
      have h1 : fderiv ℝ P (Real.cos θ, Real.sin θ) (planeBasis 1) =
          -WeylMap.partialP 0 Q (Real.cos θ, Real.sin θ) := by
        have hdef : WeylMap.partialP 1 P (Real.cos θ, Real.sin θ) =
            fderiv ℝ P (Real.cos θ, Real.sin θ) (planeBasis 1) := rfl
        linarith [hCR0 (Real.cos θ, Real.sin θ), hdef]
      rw [h0, h1]
      have he := heuler hQ_sm hQ_hom (Real.cos θ, Real.sin θ)
      dsimp only [u] at *; linarith
    rwa [heq] at hcomp
  let Ac : ℝ → ℝ := fun θ => u θ * Real.cos (k * θ) - w θ * Real.sin (k * θ)
  let Bc : ℝ → ℝ := fun θ => u θ * Real.sin (k * θ) + w θ * Real.cos (k * θ)
  have hAc_d : ∀ θ : ℝ, HasDerivAt Ac 0 θ := fun θ => by
    have hcos : HasDerivAt (fun s => Real.cos (k * s)) (-Real.sin (k * θ) * k) θ := by
      have h1 := (Real.hasDerivAt_cos (k * θ)).comp θ ((hasDerivAt_id' θ).const_mul (k : ℝ))
      simpa [Function.comp_def] using h1
    have hsin : HasDerivAt (fun s => Real.sin (k * s)) (Real.cos (k * θ) * k) θ := by
      have h1 := (Real.hasDerivAt_sin (k * θ)).comp θ ((hasDerivAt_id' θ).const_mul (k : ℝ))
      simpa [Function.comp_def] using h1
    have h := ((hu_d θ).mul hcos).sub ((hw_d θ).mul hsin)
    convert h using 1; ring
  have hBc_d : ∀ θ : ℝ, HasDerivAt Bc 0 θ := fun θ => by
    have hcos : HasDerivAt (fun s => Real.cos (k * s)) (-Real.sin (k * θ) * k) θ := by
      have h1 := (Real.hasDerivAt_cos (k * θ)).comp θ ((hasDerivAt_id' θ).const_mul (k : ℝ))
      simpa [Function.comp_def] using h1
    have hsin : HasDerivAt (fun s => Real.sin (k * s)) (Real.cos (k * θ) * k) θ := by
      have h1 := (Real.hasDerivAt_sin (k * θ)).comp θ ((hasDerivAt_id' θ).const_mul (k : ℝ))
      simpa [Function.comp_def] using h1
    have h := ((hu_d θ).mul hsin).add ((hw_d θ).mul hcos)
    convert h using 1; ring
  have hAc_const : ∀ θ, Ac θ = u 0 := fun θ => by
    have h := is_const_of_deriv_eq_zero (fun s => (hAc_d s).differentiableAt) (fun s => (hAc_d s).deriv) θ 0
    simpa [Ac] using h
  have hBc_const : ∀ θ, Bc θ = w 0 := fun θ => by
    have h := is_const_of_deriv_eq_zero (fun s => (hBc_d s).differentiableAt) (fun s => (hBc_d s).deriv) θ 0
    simpa [Bc] using h
  let a₀ := u 0
  let b₀ := w 0
  have hu_eq : ∀ θ, u θ = a₀ * Real.cos (k * θ) + b₀ * Real.sin (k * θ) := fun θ => by
    have h1 := hAc_const θ; have h2 := hBc_const θ
    have hsc := Real.sin_sq_add_cos_sq (k * θ)
    dsimp only [Ac, Bc, a₀, b₀] at h1 h2 ⊢
    linear_combination Real.cos (k * θ) * h1 + Real.sin (k * θ) * h2 - u θ * hsc
  have hw_eq : ∀ θ, w θ = -a₀ * Real.sin (k * θ) + b₀ * Real.cos (k * θ) := fun θ => by
    have h1 := hAc_const θ; have h2 := hBc_const θ
    have hsc := Real.sin_sq_add_cos_sq (k * θ)
    dsimp only [Ac, Bc, a₀, b₀] at h1 h2 ⊢
    linear_combination -Real.sin (k * θ) * h1 + Real.cos (k * θ) * h2 - w θ * hsc
  have hpos_sq : 0 < a₀ ^ 2 + b₀ ^ 2 := by
    by_contra hle
    have ha0 : a₀ = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hb0 : b₀ = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hall : ∀ v : Plane, P v = 0 ∧ Q v = 0 := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0
        have hk0 : k ≠ 0 := by omega
        have hP0 : P 0 = 0 := by have := hP_hom 0 0; rwa [zero_smul, zero_pow hk0, zero_mul] at this
        have hQ0 : Q 0 = 0 := by have := hQ_hom 0 0; rwa [zero_smul, zero_pow hk0, zero_mul] at this
        exact ⟨hP0, hQ0⟩
      · let r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
        have hsq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
          by_contra h; exact hv0 (Prod.ext (sq_eq_zero_iff.mp (by nlinarith)) (sq_eq_zero_iff.mp (by nlinarith)))
        have hr : 0 < r := Real.sqrt_pos.mpr hsq
        let α := Real.arccos (v.1 / r)
        let θ := if 0 ≤ v.2 then α else 2 * π - α
        have hv1 : v.1 / r ∈ Icc (-1 : ℝ) 1 := by
          rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hr, div_le_one hr]
          have : v.1 ^ 2 ≤ r ^ 2 := by rw [Real.sq_sqrt hsq.le]; linarith [sq_nonneg v.2]
          nlinarith [sq_abs v.1, abs_nonneg v.1]
        have hcos : Real.cos θ = v.1 / r := by
          simp only [θ]; split_ifs
          · exact Real.cos_arccos hv1.1 hv1.2
          · rw [Real.cos_two_pi_sub, Real.cos_arccos hv1.1 hv1.2]
        have hsin : Real.sin θ = v.2 / r := by
          have hsα : Real.sin α = |v.2| / r := by
            rw [Real.sin_arccos]
            have h1 : 1 - (v.1 / r) ^ 2 = (|v.2| / r) ^ 2 := by
              have hr2 : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt hsq.le
              rw [div_pow, div_pow, sq_abs]; field_simp [hr.ne']; linarith
            rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg _) hr.le)]
          simp only [θ]; split_ifs with h2
          · rw [hsα, abs_of_nonneg h2]
          · rw [Real.sin_two_pi_sub, hsα, abs_of_neg (not_le.mp h2), neg_div, neg_neg]
        have hv_eq : v = r • (Real.cos θ, Real.sin θ) := by
          ext <;> simp [hcos, hsin, mul_div_cancel₀ _ hr.ne']
        rw [hv_eq, hP_hom, hQ_hom]
        have h1 : P (Real.cos θ, Real.sin θ) = 0 := by simpa [ha0, hb0] using hw_eq θ
        have h2 : Q (Real.cos θ, Real.sin θ) = 0 := by simpa [ha0, hb0] using hu_eq θ
        simp [h1, h2]
    rcases hne with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact hv (hall v).1
    · exact hv (hall v).2
  let c_amp := Real.sqrt (a₀ ^ 2 + b₀ ^ 2)
  have hc_pos : 0 < c_amp := Real.sqrt_pos.mpr hpos_sq
  let α₀ := Real.arccos (a₀ / c_amp)
  let φ₀ := if 0 ≤ b₀ then α₀ else 2 * π - α₀
  have ha_mem : a₀ / c_amp ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
    have : a₀ ^ 2 ≤ c_amp ^ 2 := by rw [Real.sq_sqrt hpos_sq.le]; linarith [sq_nonneg b₀]
    nlinarith [sq_abs a₀, abs_nonneg a₀]
  have hcos_φ : Real.cos φ₀ = a₀ / c_amp := by
    simp only [φ₀]; split_ifs
    · exact Real.cos_arccos ha_mem.1 ha_mem.2
    · rw [Real.cos_two_pi_sub, Real.cos_arccos ha_mem.1 ha_mem.2]
  have hsin_φ : Real.sin φ₀ = b₀ / c_amp := by
    have hsα : Real.sin α₀ = |b₀| / c_amp := by
      rw [Real.sin_arccos]
      have h1 : 1 - (a₀ / c_amp) ^ 2 = (|b₀| / c_amp) ^ 2 := by
        have hc2 : c_amp ^ 2 = a₀ ^ 2 + b₀ ^ 2 := Real.sq_sqrt hpos_sq.le
        rw [div_pow, div_pow, sq_abs]; field_simp [hc_pos.ne']; linarith
      rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg _) hc_pos.le)]
    simp only [φ₀]; split_ifs with h2
    · rw [hsα, abs_of_nonneg h2]
    · rw [Real.sin_two_pi_sub, hsα, abs_of_neg (not_le.mp h2), neg_div, neg_neg]
  refine ⟨c_amp, φ₀, hc_pos, fun r θ _ => ?_⟩
  have hr_eq : (r * Real.cos θ, r * Real.sin θ) = r • (Real.cos θ, Real.sin θ) := by ext <;> simp
  rw [hr_eq, hQ_hom, hP_hom]
  have hQ_u : Q (Real.cos θ, Real.sin θ) = c_amp * Real.cos (k * θ - φ₀) := by
    rw [Real.cos_sub, hcos_φ, hsin_φ, mul_add]
    have h1 := hu_eq θ
    dsimp only [u] at h1
    rw [h1]; field_simp [hc_pos.ne']
  have hP_w : P (Real.cos θ, Real.sin θ) = -c_amp * Real.sin (k * θ - φ₀) := by
    rw [Real.sin_sub, hcos_φ, hsin_φ]
    have h1 := hw_eq θ
    dsimp only [w] at h1
    rw [h1]; field_simp [hc_pos.ne']; ring
  rw [hQ_u, hP_w]
  exact ⟨by ring, by ring⟩

/-! ## 3. Normalized Critical-Jet Theorem (Isolated Critical Point + Multiplicity `≥ 2`) -/

/-- Single-branch Newton–Banach contraction around a root `zc` of the homogeneous jet `(P, Q)`. -/
private theorem banach_center_solution
    {k : ℕ} (hk_ge2 : 2 ≤ k)
    {c_amp r₀ r₁ r_iso C_val C_der L_H c_step r : ℝ}
    (hc_pos : 0 < c_amp)
    (hr₁_lt : r₁ < r₀) (hr_iso_le : r_iso ≤ r₁)
    (hC_val_nn : 0 ≤ C_val) (hC_der_nn : 0 ≤ C_der) (hL_H_nn : 0 ≤ L_H)
    (hc_step_pos : 0 < c_step) (hc_step_le_1 : c_step ≤ 1)
    (hc_step_le_L : c_step ≤ (k * c_amp) / (32 * (L_H + 1)))
    (hr_pos : 0 < r)
    (hr_lt_iso : 2 * r < r_iso)
    (hr_le_der : r ≤ (k * c_amp) / (16 * (C_der + 1) * 2 ^ k))
    (hr_le_val : r ≤ (k * c_amp * c_step) / (8 * (C_val + 1)))
    {y x P Q : Plane → ℝ}
    (hy_bal : ContDiffOn ℝ ∞ y (Metric.ball (0 : Plane) r₀))
    (hx_bal : ContDiffOn ℝ ∞ x (Metric.ball (0 : Plane) r₀))
    (hCR : ∀ z : Plane,
      WeylMap.partialP 0 Q z = -WeylMap.partialP 1 P z ∧
      WeylMap.partialP 1 Q z = WeylMap.partialP 0 P z)
    (hpa_hom : ∀ (a : Fin 2) (t : ℝ) (z : Plane),
      WeylMap.partialP a P (t • z) = t ^ (k - 1) * WeylMap.partialP a P z)
    (hL_H : ∀ a : Fin 2, ∀ u₁ ∈ Metric.closedBall (0 : Plane) 2, ∀ u₂ ∈ Metric.closedBall (0 : Plane) 2,
      |WeylMap.partialP a P u₁ - WeylMap.partialP a P u₂| ≤ L_H * ‖u₁ - u₂‖)
    (hVal : ∀ z ∈ Metric.closedBall (0 : Plane) r₁,
      |y z - P z| ≤ C_val * ‖z‖ ^ (k + 1) ∧ |x z - Q z| ≤ C_val * ‖z‖ ^ (k + 1))
    (hDer : ∀ z ∈ Metric.closedBall (0 : Plane) r₁, ∀ a : Fin 2,
      |WeylMap.partialP a y z - WeylMap.partialP a P z| ≤ C_der * ‖z‖ ^ k ∧
      |WeylMap.partialP a x z - WeylMap.partialP a Q z| ≤ C_der * ‖z‖ ^ k)
    {zc w : Plane}
    (hzc_norm : ‖zc‖ ≤ r)
    (hHzc : (P zc, Q zc) = w)
    (hDsq_eq : WeylMap.partialP 0 P zc ^ 2 + WeylMap.partialP 1 P zc ^ 2 =
      (k * c_amp * r ^ (k - 1)) ^ 2) :
    ∃ z_sol ∈ Metric.closedBall zc (c_step * r), (y z_sol, x z_sol) = w := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let p0 := WeylMap.partialP 0 P zc
  let p1 := WeylMap.partialP 1 P zc
  let Dsq := p0 ^ 2 + p1 ^ 2
  have hscale_pos : 0 < (k : ℝ) * c_amp * r ^ (k - 1) := by positivity
  have hDsq_pos : 0 < Dsq := by change p0 ^ 2 + p1 ^ 2 > 0; rw [hDsq_eq]; positivity
  let Linv : Plane →L[ℝ] Plane :=
    ((Dsq⁻¹ * p0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (Dsq⁻¹ * (-p1)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((Dsq⁻¹ * p1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (Dsq⁻¹ * p0) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLinv_norm : ∀ u : Plane, ‖Linv u‖ ≤ (2 / ((k : ℝ) * c_amp * r ^ (k - 1))) * ‖u‖ := by
    intro u
    have hp0_le : |p0| ≤ (k : ℝ) * c_amp * r ^ (k - 1) := by
      have : p0 ^ 2 ≤ ((k : ℝ) * c_amp * r ^ (k - 1)) ^ 2 := by
        linarith only [hDsq_eq, sq_nonneg p1]
      rw [← sq_abs p0] at this; nlinarith only [this, abs_nonneg p0, hscale_pos]
    have hp1_le : |p1| ≤ (k : ℝ) * c_amp * r ^ (k - 1) := by
      have : p1 ^ 2 ≤ ((k : ℝ) * c_amp * r ^ (k - 1)) ^ 2 := by
        linarith only [hDsq_eq, sq_nonneg p0]
      rw [← sq_abs p1] at this; nlinarith only [this, abs_nonneg p1, hscale_pos]
    have hu1 : |u.1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_fst_le u
    have hu2 : |u.2| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_snd_le u
    have heq : Dsq⁻¹ * (2 * ((k : ℝ) * c_amp * r ^ (k - 1))) = 2 / ((k : ℝ) * c_amp * r ^ (k - 1)) := by
      change (p0 ^ 2 + p1 ^ 2)⁻¹ * _ = _; rw [hDsq_eq]; field_simp [hscale_pos.ne']
    have h1 : |(Dsq⁻¹ * p0) * u.1 + (Dsq⁻¹ * (-p1)) * u.2| ≤ (2 / ((k : ℝ) * c_amp * r ^ (k - 1))) * ‖u‖ := by
      have ha := abs_add_le ((Dsq⁻¹ * p0) * u.1) ((Dsq⁻¹ * (-p1)) * u.2)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hDsq_pos)] at ha
      have hsub : Dsq⁻¹ * |p0| * |u.1| + Dsq⁻¹ * |p1| * |u.2| ≤
          Dsq⁻¹ * (2 * ((k : ℝ) * c_amp * r ^ (k - 1))) * ‖u‖ := by
        have hle1 : |p0| * |u.1| ≤ ((k : ℝ) * c_amp * r ^ (k - 1)) * ‖u‖ :=
          mul_le_mul hp0_le hu1 (abs_nonneg _) hscale_pos.le
        have hle2 : |p1| * |u.2| ≤ ((k : ℝ) * c_amp * r ^ (k - 1)) * ‖u‖ :=
          mul_le_mul hp1_le hu2 (abs_nonneg _) hscale_pos.le
        have h3 := mul_le_mul_of_nonneg_left (add_le_add hle1 hle2) (inv_pos.mpr hDsq_pos).le
        linarith only [h3]
      rw [heq] at hsub
      exact ha.trans hsub
    have h2 : |(Dsq⁻¹ * p1) * u.1 + (Dsq⁻¹ * p0) * u.2| ≤ (2 / ((k : ℝ) * c_amp * r ^ (k - 1))) * ‖u‖ := by
      have ha := abs_add_le ((Dsq⁻¹ * p1) * u.1) ((Dsq⁻¹ * p0) * u.2)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hDsq_pos)] at ha
      have hsub : Dsq⁻¹ * |p1| * |u.1| + Dsq⁻¹ * |p0| * |u.2| ≤
          Dsq⁻¹ * (2 * ((k : ℝ) * c_amp * r ^ (k - 1))) * ‖u‖ := by
        have hle1 : |p1| * |u.1| ≤ ((k : ℝ) * c_amp * r ^ (k - 1)) * ‖u‖ :=
          mul_le_mul hp1_le hu1 (abs_nonneg _) hscale_pos.le
        have hle2 : |p0| * |u.2| ≤ ((k : ℝ) * c_amp * r ^ (k - 1)) * ‖u‖ :=
          mul_le_mul hp0_le hu2 (abs_nonneg _) hscale_pos.le
        have h3 := mul_le_mul_of_nonneg_left (add_le_add hle1 hle2) (inv_pos.mpr hDsq_pos).le
        linarith only [h3]
      rw [heq] at hsub
      exact ha.trans hsub
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    exact ⟨by simpa only [Linv, ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] using h1,
      by simpa only [Linv, ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] using h2⟩
  have hLinv_inj : Function.Injective Linv := by
    intro u₁ u₂ huv
    have h1 : Dsq⁻¹ * (p0 * u₁.1 - p1 * u₁.2) = Dsq⁻¹ * (p0 * u₂.1 - p1 * u₂.2) := by
      have hf := congrArg Prod.fst huv
      simp only [Linv, ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at hf
      linear_combination hf
    have h2 : Dsq⁻¹ * (p1 * u₁.1 + p0 * u₁.2) = Dsq⁻¹ * (p1 * u₂.1 + p0 * u₂.2) := by
      have hs := congrArg Prod.snd huv
      simp only [Linv, ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at hs
      linear_combination hs
    have h1' := mul_left_cancel₀ (inv_pos.mpr hDsq_pos).ne' h1
    have h2' := mul_left_cancel₀ (inv_pos.mpr hDsq_pos).ne' h2
    ext
    · have : Dsq * (u₁.1 - u₂.1) = 0 := by dsimp only [Dsq]; linear_combination p0 * h1' + p1 * h2'
      linarith only [(mul_eq_zero.mp this).resolve_left hDsq_pos.ne']
    · have : Dsq * (u₁.2 - u₂.2) = 0 := by dsimp only [Dsq]; linear_combination (-p1) * h1' + p0 * h2'
      linarith only [(mul_eq_zero.mp this).resolve_left hDsq_pos.ne']
  let B : Set Plane := Metric.closedBall zc (c_step * r)
  let T : Plane → Plane := fun v => v - Linv ((y v, x v) - w)
  have hB_norm : ∀ v ∈ B, ‖v‖ ≤ 2 * r := fun v hv => by
    have hdist : ‖v - zc‖ ≤ c_step * r := by simpa [B, dist_eq_norm] using hv
    have hcr : c_step * r ≤ r := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hc_step_le_1 hr_pos.le
    calc ‖v‖ = ‖(v - zc) + zc‖ := by abel_nf
      _ ≤ ‖v - zc‖ + ‖zc‖ := norm_add_le _ _
      _ ≤ c_step * r + r := add_le_add hdist hzc_norm
      _ ≤ 2 * r := by linarith only [hcr]
  have hB_sub_cl : B ⊆ Metric.closedBall (0 : Plane) r₁ := fun v hv => by
    have h1 : ‖v‖ ≤ 2 * r := hB_norm v hv
    simpa using (h1.trans (hr_lt_iso.le.trans hr_iso_le))
  have hB_sub_bal : B ⊆ Metric.ball (0 : Plane) r₀ :=
    hB_sub_cl.trans (Metric.closedBall_subset_ball hr₁_lt)
  have hT_fderiv : ∀ v ∈ B, DifferentiableAt ℝ T v ∧ ‖fderiv ℝ T v‖ ≤ (1 / 2 : ℝ) := by
    intro v hv
    have hdy : DifferentiableAt ℝ y v :=
      (hy_bal.contDiffAt (Metric.isOpen_ball.mem_nhds (hB_sub_bal hv))).differentiableAt (by simp)
    have hdx : DifferentiableAt ℝ x v :=
      (hx_bal.contDiffAt (Metric.isOpen_ball.mem_nhds (hB_sub_bal hv))).differentiableAt (by simp)
    have hTd : HasFDerivAt T
        (ContinuousLinearMap.id ℝ Plane - Linv.comp ((fderiv ℝ y v).prod (fderiv ℝ x v))) v := by
      have h1 := (hdy.hasFDerivAt.prodMk hdx.hasFDerivAt).sub_const w
      exact (hasFDerivAt_id v).sub (Linv.hasFDerivAt.comp v h1)
    refine ⟨hTd.differentiableAt, ?_⟩
    rw [hTd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    let diff_vec : Plane :=
      ((p0 - WeylMap.partialP 0 y v) * u.1 + (p1 - WeylMap.partialP 1 y v) * u.2,
       (-p1 - WeylMap.partialP 0 x v) * u.1 + (p0 - WeylMap.partialP 1 x v) * u.2)
    have hid : (ContinuousLinearMap.id ℝ Plane - Linv.comp ((fderiv ℝ y v).prod (fderiv ℝ x v))) u =
        Linv diff_vec := by
      have hsplit : u = u.1 • planeBasis 0 + u.2 • planeBasis 1 := by ext <;> simp [planeBasis]
      have hfy : fderiv ℝ y v u = u.1 * WeylMap.partialP 0 y v + u.2 * WeylMap.partialP 1 y v := by
        conv_lhs => rw [hsplit]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
      have hfx : fderiv ℝ x v u = u.1 * WeylMap.partialP 0 x v + u.2 * WeylMap.partialP 1 x v := by
        conv_lhs => rw [hsplit]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
      ext
      · simp only [_root_.sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Prod.fst_sub,
          Linv, diff_vec, hfy, hfx, _root_.add_apply,
          _root_.smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        have : Dsq⁻¹ * Dsq = 1 := inv_mul_cancel₀ hDsq_pos.ne'
        dsimp only [Dsq] at this ⊢
        linear_combination u.1 * this.symm
      · simp only [_root_.sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Prod.snd_sub,
          Linv, diff_vec, hfy, hfx, _root_.add_apply,
          _root_.smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        have : Dsq⁻¹ * Dsq = 1 := inv_mul_cancel₀ hDsq_pos.ne'
        dsimp only [Dsq] at this ⊢
        linear_combination u.2 * this.symm
    rw [hid]
    have hlip_P : ∀ a : Fin 2, |WeylMap.partialP a P zc - WeylMap.partialP a P v| ≤
        L_H * c_step * r ^ (k - 1) := by
      intro a
      have hz_sc : r⁻¹ • zc ∈ Metric.closedBall (0 : Plane) 2 := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos)]
        have h1 : r⁻¹ * ‖zc‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hzc_norm (inv_pos.mpr hr_pos).le
        rw [inv_mul_cancel₀ hr_pos.ne'] at h1; linarith only [h1]
      have hv_sc : r⁻¹ • v ∈ Metric.closedBall (0 : Plane) 2 := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos)]
        have h1 : r⁻¹ * ‖v‖ ≤ r⁻¹ * (2 * r) := mul_le_mul_of_nonneg_left (hB_norm v hv) (inv_pos.mpr hr_pos).le
        have heq : r⁻¹ * (2 * r) = 2 := by field_simp [hr_pos.ne']
        linarith only [h1, heq]
      have hresc1 : WeylMap.partialP a P zc = r ^ (k - 1) * WeylMap.partialP a P (r⁻¹ • zc) := by
        have := hpa_hom a r (r⁻¹ • zc)
        rw [smul_inv_smul₀ hr_pos.ne'] at this; exact this
      have hresc2 : WeylMap.partialP a P v = r ^ (k - 1) * WeylMap.partialP a P (r⁻¹ • v) := by
        have := hpa_hom a r (r⁻¹ • v)
        rw [smul_inv_smul₀ hr_pos.ne'] at this; exact this
      rw [hresc1, hresc2, ← mul_sub, abs_mul, abs_of_pos (pow_pos hr_pos _)]
      have hL := hL_H a _ hz_sc _ hv_sc
      have hdist_sc : ‖r⁻¹ • zc - r⁻¹ • v‖ ≤ c_step := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), norm_sub_rev]
        have hd : ‖v - zc‖ ≤ c_step * r := by simpa [B, dist_eq_norm] using hv
        calc r⁻¹ * ‖v - zc‖ ≤ r⁻¹ * (c_step * r) := mul_le_mul_of_nonneg_left hd (inv_pos.mpr hr_pos).le
          _ = c_step := by field_simp [hr_pos.ne']
      calc r ^ (k - 1) * |WeylMap.partialP a P (r⁻¹ • zc) - WeylMap.partialP a P (r⁻¹ • v)|
          ≤ r ^ (k - 1) * (L_H * ‖r⁻¹ • zc - r⁻¹ • v‖) := mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ r ^ (k - 1) * (L_H * c_step) := by gcongr
        _ = L_H * c_step * r ^ (k - 1) := by ring
    have hrem_bd : ∀ a : Fin 2,
        |WeylMap.partialP a P v - WeylMap.partialP a y v| ≤ C_der * (2 * r) ^ k ∧
        |WeylMap.partialP a Q v - WeylMap.partialP a x v| ≤ C_der * (2 * r) ^ k := by
      intro a
      have hv_cl := hB_sub_cl hv
      have hpow_v : ‖v‖ ^ k ≤ (2 * r) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hB_norm v hv) k
      have hD := hDer v hv_cl a
      exact ⟨by rw [abs_sub_comm]; exact hD.1.trans (mul_le_mul_of_nonneg_left hpow_v hC_der_nn),
             by rw [abs_sub_comm]; exact hD.2.trans (mul_le_mul_of_nonneg_left hpow_v hC_der_nn)⟩
    have hsmall_L : L_H * c_step ≤ ((k : ℝ) * c_amp) / 16 := by
      have h1 := mul_le_mul_of_nonneg_left hc_step_le_L hL_H_nn
      have hden : 0 < 32 * (L_H + 1) := by positivity
      have hkc : 0 < (k : ℝ) * c_amp := mul_pos hk_pos hc_pos
      have h2 : L_H * (((k : ℝ) * c_amp) / (32 * (L_H + 1))) ≤ ((k : ℝ) * c_amp) / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 16)]
        nlinarith only [hkc, hL_H_nn]
      exact h1.trans h2
    have hsmall_C : C_der * 2 ^ k * r ≤ ((k : ℝ) * c_amp) / 16 := by
      have h1 := mul_le_mul_of_nonneg_left hr_le_der (by positivity : 0 ≤ C_der * 2 ^ k)
      have hden : 0 < 16 * (C_der + 1) * 2 ^ k := by positivity
      have hkc2 : 0 < (k : ℝ) * c_amp * 2 ^ k := by positivity
      have h2 : (C_der * 2 ^ k) * (((k : ℝ) * c_amp) / (16 * (C_der + 1) * 2 ^ k)) ≤ ((k : ℝ) * c_amp) / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 16)]
        have hmul : C_der * 2 ^ k * ((k : ℝ) * c_amp) * 16 = 16 * C_der * ((k : ℝ) * c_amp * 2 ^ k) := by ring
        have hrhs : (k : ℝ) * c_amp * (16 * (C_der + 1) * 2 ^ k) =
            16 * C_der * ((k : ℝ) * c_amp * 2 ^ k) + 16 * ((k : ℝ) * c_amp * 2 ^ k) := by ring
        linarith only [hmul, hrhs, hkc2]
      exact h1.trans h2
    have hent_bd : ∀ E : ℝ,
        E = p0 - WeylMap.partialP 0 y v ∨ E = p1 - WeylMap.partialP 1 y v ∨
        E = -p1 - WeylMap.partialP 0 x v ∨ E = p0 - WeylMap.partialP 1 x v →
        |E| ≤ ((k : ℝ) * c_amp * r ^ (k - 1)) / 8 := by
      intro E hE
      have hks : k = (k - 1) + 1 := by omega
      have h2rk : C_der * (2 * r) ^ k = (C_der * 2 ^ k * r) * r ^ (k - 1) := by
        have hrk : r ^ k = r ^ (k - 1) * r := by
          calc r ^ k = r ^ ((k - 1) + 1) := congrArg (r ^ ·) hks
            _ = r ^ (k - 1) * r := pow_succ r (k - 1)
        rw [mul_pow, hrk]; ring
      have htot : L_H * c_step * r ^ (k - 1) + C_der * (2 * r) ^ k ≤ ((k : ℝ) * c_amp * r ^ (k - 1)) / 8 := by
        rw [h2rk]
        have h1 := mul_le_mul_of_nonneg_right (add_le_add hsmall_L hsmall_C) (pow_nonneg hr_pos.le (k - 1))
        linarith only [h1]
      rcases hE with rfl | rfl | rfl | rfl
      · calc |p0 - WeylMap.partialP 0 y v|
            = |(p0 - WeylMap.partialP 0 P v) + (WeylMap.partialP 0 P v - WeylMap.partialP 0 y v)| := by ring_nf
          _ ≤ |p0 - WeylMap.partialP 0 P v| + |WeylMap.partialP 0 P v - WeylMap.partialP 0 y v| := abs_add_le _ _
          _ ≤ L_H * c_step * r ^ (k - 1) + C_der * (2 * r) ^ k := add_le_add (hlip_P 0) (hrem_bd 0).1
          _ ≤ _ := htot
      · calc |p1 - WeylMap.partialP 1 y v|
            = |(p1 - WeylMap.partialP 1 P v) + (WeylMap.partialP 1 P v - WeylMap.partialP 1 y v)| := by ring_nf
          _ ≤ |p1 - WeylMap.partialP 1 P v| + |WeylMap.partialP 1 P v - WeylMap.partialP 1 y v| := abs_add_le _ _
          _ ≤ L_H * c_step * r ^ (k - 1) + C_der * (2 * r) ^ k := add_le_add (hlip_P 1) (hrem_bd 1).1
          _ ≤ _ := htot
      · have hQ0v : WeylMap.partialP 0 Q v = -WeylMap.partialP 1 P v := (hCR v).1
        calc |-p1 - WeylMap.partialP 0 x v|
            = |-(p1 - WeylMap.partialP 1 P v) + (WeylMap.partialP 0 Q v - WeylMap.partialP 0 x v)| := by
                rw [hQ0v]; ring_nf
          _ ≤ |-(p1 - WeylMap.partialP 1 P v)| + |WeylMap.partialP 0 Q v - WeylMap.partialP 0 x v| := abs_add_le _ _
          _ = |p1 - WeylMap.partialP 1 P v| + |WeylMap.partialP 0 Q v - WeylMap.partialP 0 x v| := by rw [abs_neg]
          _ ≤ L_H * c_step * r ^ (k - 1) + C_der * (2 * r) ^ k := add_le_add (hlip_P 1) (hrem_bd 0).2
          _ ≤ _ := htot
      · have hQ1v : WeylMap.partialP 1 Q v = WeylMap.partialP 0 P v := (hCR v).2
        calc |p0 - WeylMap.partialP 1 x v|
            = |(p0 - WeylMap.partialP 0 P v) + (WeylMap.partialP 1 Q v - WeylMap.partialP 1 x v)| := by
                rw [hQ1v]; ring_nf
          _ ≤ |p0 - WeylMap.partialP 0 P v| + |WeylMap.partialP 1 Q v - WeylMap.partialP 1 x v| := abs_add_le _ _
          _ ≤ L_H * c_step * r ^ (k - 1) + C_der * (2 * r) ^ k := add_le_add (hlip_P 0) (hrem_bd 1).2
          _ ≤ _ := htot
    have hu1 : |u.1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_fst_le u
    have hu2 : |u.2| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_snd_le u
    have hdiff_norm : ‖diff_vec‖ ≤ (((k : ℝ) * c_amp * r ^ (k - 1)) / 4) * ‖u‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
      constructor
      · calc |(p0 - WeylMap.partialP 0 y v) * u.1 + (p1 - WeylMap.partialP 1 y v) * u.2|
            ≤ |p0 - WeylMap.partialP 0 y v| * |u.1| + |p1 - WeylMap.partialP 1 y v| * |u.2| := by
                simpa [abs_mul] using abs_add_le ((p0 - WeylMap.partialP 0 y v) * u.1) ((p1 - WeylMap.partialP 1 y v) * u.2)
          _ ≤ (((k : ℝ) * c_amp * r ^ (k - 1)) / 8) * ‖u‖ + (((k : ℝ) * c_amp * r ^ (k - 1)) / 8) * ‖u‖ :=
                add_le_add (mul_le_mul (hent_bd _ (Or.inl rfl)) hu1 (abs_nonneg _) (by positivity))
                  (mul_le_mul (hent_bd _ (Or.inr (Or.inl rfl))) hu2 (abs_nonneg _) (by positivity))
          _ = (((k : ℝ) * c_amp * r ^ (k - 1)) / 4) * ‖u‖ := by ring
      · calc |(-p1 - WeylMap.partialP 0 x v) * u.1 + (p0 - WeylMap.partialP 1 x v) * u.2|
            ≤ |-p1 - WeylMap.partialP 0 x v| * |u.1| + |p0 - WeylMap.partialP 1 x v| * |u.2| := by
                simpa [abs_mul] using abs_add_le ((-p1 - WeylMap.partialP 0 x v) * u.1) ((p0 - WeylMap.partialP 1 x v) * u.2)
          _ ≤ (((k : ℝ) * c_amp * r ^ (k - 1)) / 8) * ‖u‖ + (((k : ℝ) * c_amp * r ^ (k - 1)) / 8) * ‖u‖ :=
                add_le_add (mul_le_mul (hent_bd _ (Or.inr (Or.inr (Or.inl rfl)))) hu1 (abs_nonneg _) (by positivity))
                  (mul_le_mul (hent_bd _ (Or.inr (Or.inr (Or.inr rfl)))) hu2 (abs_nonneg _) (by positivity))
          _ = (((k : ℝ) * c_amp * r ^ (k - 1)) / 4) * ‖u‖ := by ring
    calc ‖Linv diff_vec‖
        ≤ (2 / ((k : ℝ) * c_amp * r ^ (k - 1))) * ‖diff_vec‖ := hLinv_norm diff_vec
      _ ≤ (2 / ((k : ℝ) * c_amp * r ^ (k - 1))) * ((((k : ℝ) * c_amp * r ^ (k - 1)) / 4) * ‖u‖) :=
            mul_le_mul_of_nonneg_left hdiff_norm (by positivity)
      _ = (1 / 2 : ℝ) * ‖u‖ := by field_simp [hscale_pos.ne']; ring
  have hT_lip : ∀ v₁ ∈ B, ∀ v₂ ∈ B, dist (T v₁) (T v₂) ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂
    have h1 := (convex_closedBall zc (c_step * r)).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv => (hT_fderiv v hv).1) (fun v hv => (hT_fderiv v hv).2) hv₂ hv₁
    simpa [dist_eq_norm] using h1
  have hT_center : ‖T zc - zc‖ ≤ (1 / 2 : ℝ) * (c_step * r) := by
    have hsub : T zc - zc = -Linv ((y zc - P zc, x zc - Q zc)) := by
      simp only [T]; rw [← hHzc]; simp only [Prod.mk_sub_mk]; abel
    rw [hsub, norm_neg]
    have hzc_cl : zc ∈ Metric.closedBall (0 : Plane) r₁ :=
      hB_sub_cl (Metric.mem_closedBall_self (by positivity))
    have hpow_zc : ‖zc‖ ^ (k + 1) ≤ r ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hzc_norm _
    have hV := hVal zc hzc_cl
    have hrem_zc : ‖(y zc - P zc, x zc - Q zc)‖ ≤ C_val * r ^ (k + 1) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
      exact ⟨hV.1.trans (mul_le_mul_of_nonneg_left hpow_zc hC_val_nn),
             hV.2.trans (mul_le_mul_of_nonneg_left hpow_zc hC_val_nn)⟩
    have hks : k + 1 = (k - 1) + 2 := by omega
    have hrk1 : r ^ (k + 1) = r ^ (k - 1) * r ^ 2 := by
      calc r ^ (k + 1) = r ^ ((k - 1) + 2) := congrArg (r ^ ·) hks
        _ = r ^ (k - 1) * r ^ 2 := pow_add r (k - 1) 2
    calc ‖Linv (y zc - P zc, x zc - Q zc)‖
        ≤ (2 / ((k : ℝ) * c_amp * r ^ (k - 1))) * ‖(y zc - P zc, x zc - Q zc)‖ := hLinv_norm _
      _ ≤ (2 / ((k : ℝ) * c_amp * r ^ (k - 1))) * (C_val * r ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hrem_zc (by positivity)
      _ = ((2 * C_val * r) / ((k : ℝ) * c_amp)) * r := by
            rw [hrk1]; field_simp [hscale_pos.ne', hr_pos.ne', (pow_pos hr_pos (k - 1)).ne']
      _ ≤ (1 / 2 : ℝ) * (c_step * r) := by
            have hkcs : 0 < (k : ℝ) * c_amp * c_step := by positivity
            have h1 : 2 * C_val * r ≤ ((k : ℝ) * c_amp * c_step) / 4 := by
              have hstep := mul_le_mul_of_nonneg_left hr_le_val (by positivity : 0 ≤ 2 * C_val)
              have hden : 0 < 8 * (C_val + 1) := by positivity
              have h2 : (2 * C_val) * (((k : ℝ) * c_amp * c_step) / (8 * (C_val + 1))) ≤
                  ((k : ℝ) * c_amp * c_step) / 4 := by
                rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
                have hl : 2 * C_val * ((k : ℝ) * c_amp * c_step) * 4 =
                    8 * C_val * ((k : ℝ) * c_amp * c_step) := by ring
                have hr : (k : ℝ) * c_amp * c_step * (8 * (C_val + 1)) =
                    8 * C_val * ((k : ℝ) * c_amp * c_step) + 8 * ((k : ℝ) * c_amp * c_step) := by ring
                linarith only [hl, hr, hkcs]
              exact hstep.trans h2
            have h2 : (2 * C_val * r) / ((k : ℝ) * c_amp) ≤ c_step / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
              have heq : c_step * ((k : ℝ) * c_amp) = (k : ℝ) * c_amp * c_step := by ring
              linarith only [h1, heq, hkcs]
            have h3 := mul_le_mul_of_nonneg_right h2 hr_pos.le
            linarith only [h3]
  have hT_maps : MapsTo T B B := by
    intro v hv
    have hd1 : dist (T v) (T zc) ≤ (1 / 2 : ℝ) * (c_step * r) := by
      have := hT_lip v hv zc (Metric.mem_closedBall_self (by positivity))
      have hdv : dist v zc ≤ c_step * r := by simpa [B] using hv
      linarith only [this, hdv]
    have hd2 : dist (T zc) zc ≤ (1 / 2 : ℝ) * (c_step * r) := by rwa [dist_eq_norm]
    change dist (T v) zc ≤ c_step * r
    linarith only [dist_triangle (T v) (T zc) zc, hd1, hd2]
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let TB : B → B := fun v => ⟨T v.1, hT_maps v.2⟩
  have hK : ContractingWith (1 / 2 : NNReal) TB := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_⟩
    simpa [TB, Subtype.dist_eq] using hT_lip v₁.1 v₁.2 v₂.1 v₂.2
  have hfix := hK.exists_fixedPoint ⟨zc, Metric.mem_closedBall_self (by positivity)⟩
    (edist_ne_top _ _)
  obtain ⟨v_fix, hv_fix⟩ := hfix
  have hTv : T v_fix.1 = v_fix.1 := congrArg Subtype.val hv_fix.1
  have hLinv0 : Linv ((y v_fix.1, x v_fix.1) - w) = Linv 0 := by
    rw [map_zero]; simp only [T] at hTv; exact sub_eq_self.mp hTv
  have hFw : (y v_fix.1, x v_fix.1) = w := sub_eq_zero.mp (hLinv_inj hLinv0)
  exact ⟨v_fix.1, v_fix.2, hFw⟩

/-- Newton–Banach multiplicity `≥ 2` from a non-vanishing homogeneous harmonic jet of degree `k ≥ 2`. -/
private theorem banach_mult_two_of_polar_jet
    {k : ℕ} (hk_ge2 : 2 ≤ k)
    {c_amp φ₀ r₀ r₁ r_iso C_val C_der L_H : ℝ}
    (hc_pos : 0 < c_amp)
    (hr₁_lt : r₁ < r₀) (hr_iso_pos : 0 < r_iso) (hr_iso_le : r_iso ≤ r₁)
    (hC_val_nn : 0 ≤ C_val) (hC_der_nn : 0 ≤ C_der) (hL_H_nn : 0 ≤ L_H)
    {y x P Q : Plane → ℝ}
    (hy_bal : ContDiffOn ℝ ∞ y (Metric.ball (0 : Plane) r₀))
    (hx_bal : ContDiffOn ℝ ∞ x (Metric.ball (0 : Plane) r₀))
    (hCR : ∀ z : Plane,
      WeylMap.partialP 0 Q z = -WeylMap.partialP 1 P z ∧
      WeylMap.partialP 1 Q z = WeylMap.partialP 0 P z)
    (hpolar : ∀ r θ : ℝ, 0 ≤ r →
      Q (r * Real.cos θ, r * Real.sin θ) = c_amp * r ^ k * Real.cos (k * θ - φ₀) ∧
      P (r * Real.cos θ, r * Real.sin θ) = -c_amp * r ^ k * Real.sin (k * θ - φ₀))
    (hgradP_sq : ∀ r θ : ℝ, 0 < r →
      WeylMap.partialP 0 P (r * Real.cos θ, r * Real.sin θ) ^ 2 +
      WeylMap.partialP 1 P (r * Real.cos θ, r * Real.sin θ) ^ 2 =
      (k * c_amp * r ^ (k - 1)) ^ 2)
    (hpa_hom : ∀ (a : Fin 2) (t : ℝ) (z : Plane),
      WeylMap.partialP a P (t • z) = t ^ (k - 1) * WeylMap.partialP a P z)
    (hL_H : ∀ a : Fin 2, ∀ u₁ ∈ Metric.closedBall (0 : Plane) 2, ∀ u₂ ∈ Metric.closedBall (0 : Plane) 2,
      |WeylMap.partialP a P u₁ - WeylMap.partialP a P u₂| ≤ L_H * ‖u₁ - u₂‖)
    (hVal : ∀ z ∈ Metric.closedBall (0 : Plane) r₁,
      |y z - P z| ≤ C_val * ‖z‖ ^ (k + 1) ∧ |x z - Q z| ≤ C_val * ‖z‖ ^ (k + 1))
    (hDer : ∀ z ∈ Metric.closedBall (0 : Plane) r₁, ∀ a : Fin 2,
      |WeylMap.partialP a y z - WeylMap.partialP a P z| ≤ C_der * ‖z‖ ^ k ∧
      |WeylMap.partialP a x z - WeylMap.partialP a Q z| ≤ C_der * ‖z‖ ^ k) :
    ∃ δ > 0, ∀ w ∈ Metric.ball (0 : Plane) δ, w ≠ 0 →
      ∃ z₁ ∈ Metric.ball (0 : Plane) r_iso, ∃ z₂ ∈ Metric.ball (0 : Plane) r_iso,
        z₁ ≠ z₂ ∧ (y z₁, x z₁) = w ∧ (y z₂, x z₂) = w := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let c_step : ℝ := min (1 / (4 * (k : ℝ))) ((k * c_amp) / (32 * (L_H + 1)))
  have hc_step_pos : 0 < c_step := lt_min (by positivity) (div_pos (by positivity) (by positivity))
  have hc_step_le_4k : c_step ≤ 1 / (4 * (k : ℝ)) := min_le_left _ _
  have hc_step_le_L : c_step ≤ (k * c_amp) / (32 * (L_H + 1)) := min_le_right _ _
  have hc_step_le_1 : c_step ≤ 1 := hc_step_le_4k.trans (by
    rw [div_le_one (by positivity)]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
    linarith only [hk2])
  let r_ban : ℝ := min (min (r_iso / 2) (1 / 2))
    (min ((k * c_amp) / (16 * (C_der + 1) * 2 ^ k)) ((k * c_amp * c_step) / (8 * (C_val + 1))))
  have hr_ban_pos : 0 < r_ban := by
    refine lt_min (lt_min (half_pos hr_iso_pos) (by norm_num))
      (lt_min (div_pos (by positivity) (by positivity)) (div_pos (by positivity) (by positivity)))
  have hr_ban_iso : r_ban ≤ r_iso / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_ban_der : r_ban ≤ (k * c_amp) / (16 * (C_der + 1) * 2 ^ k) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_ban_val : r_ban ≤ (k * c_amp * c_step) / (8 * (C_val + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let δ : ℝ := (c_amp * r_ban ^ k) / 2
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun w hw hw0 => ?_⟩
  let ρ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
  have hρ_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra h
    exact hw0 (Prod.ext (sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg w.1, sq_nonneg w.2]))
      (sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg w.1, sq_nonneg w.2])))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ_sq
  have hρ_lt : ρ < c_amp * r_ban ^ k := by
    have hw1 : |w.1| < δ := by
      have := (norm_fst_le w).trans_lt (by simpa using hw : ‖w‖ < δ); simpa [Real.norm_eq_abs] using this
    have hw2 : |w.2| < δ := by
      have := (norm_snd_le w).trans_lt (by simpa using hw : ‖w‖ < δ); simpa [Real.norm_eq_abs] using this
    have hsq_lt : w.1 ^ 2 + w.2 ^ 2 < (c_amp * r_ban ^ k) ^ 2 := by
      have h1 : w.1 ^ 2 < δ ^ 2 := by rw [← sq_abs w.1]; exact sq_lt_sq' (by linarith only [abs_nonneg w.1, hw1]) hw1
      have h2 : w.2 ^ 2 < δ ^ 2 := by rw [← sq_abs w.2]; exact sq_lt_sq' (by linarith only [abs_nonneg w.2, hw2]) hw2
      dsimp only [δ] at h1 h2
      have hpos_cr : 0 < (c_amp * r_ban ^ k) ^ 2 := by positivity
      linarith only [h1, h2, hpos_cr, show ((c_amp * r_ban ^ k) / 2) ^ 2 = (c_amp * r_ban ^ k) ^ 2 / 4 by ring]
    exact (Real.sqrt_lt' (by positivity)).mpr hsq_lt
  let r : ℝ := (ρ / c_amp) ^ ((k : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hρ_pos hc_pos) _
  have hr_pow : c_amp * r ^ k = ρ := by
    have h1 : r ^ k = ρ / c_amp := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul (div_pos hρ_pos hc_pos).le]
      have hk_ne0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [inv_mul_cancel₀ hk_ne0, Real.rpow_one]
    rw [h1, mul_div_cancel₀ _ hc_pos.ne']
  have hr_lt_ban : r < r_ban := by
    by_contra hge
    have h1 : r_ban ^ k ≤ r ^ k := pow_le_pow_left₀ hr_ban_pos.le (not_lt.mp hge) k
    have h2 : c_amp * r_ban ^ k ≤ ρ := by rw [← hr_pow]; exact mul_le_mul_of_nonneg_left h1 hc_pos.le
    linarith only [h2, hρ_lt]
  let αw := Real.arccos (w.2 / ρ)
  let α := if 0 ≤ -w.1 then αw else 2 * π - αw
  have hw2_mem : w.2 / ρ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]
    have : w.2 ^ 2 ≤ ρ ^ 2 := by rw [Real.sq_sqrt hρ_sq.le]; linarith only [sq_nonneg w.1]
    rw [← sq_abs w.2] at this
    nlinarith only [this, abs_nonneg w.2, hρ_pos]
  have hcos_α : Real.cos α = w.2 / ρ := by
    simp only [α]; split_ifs
    · exact Real.cos_arccos hw2_mem.1 hw2_mem.2
    · rw [Real.cos_two_pi_sub, Real.cos_arccos hw2_mem.1 hw2_mem.2]
  have hsin_α : Real.sin α = -w.1 / ρ := by
    have hsα : Real.sin αw = |-w.1| / ρ := by
      rw [Real.sin_arccos]
      have h1 : 1 - (w.2 / ρ) ^ 2 = (|-w.1| / ρ) ^ 2 := by
        have hr2 : ρ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt hρ_sq.le
        rw [div_pow, div_pow, sq_abs]; field_simp [hρ_pos.ne']; linarith only [hr2]
      rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg _) hρ_pos.le)]
    simp only [α]; split_ifs with h2
    · rw [hsα, abs_of_nonneg h2]
    · rw [Real.sin_two_pi_sub, hsα, abs_of_neg (not_le.mp h2), neg_div, neg_neg]
  let θ₁ : ℝ := (α + φ₀) / k
  let θ₂ : ℝ := (α + φ₀ + 2 * π) / k
  let z₁ : Plane := (r * Real.cos θ₁, r * Real.sin θ₁)
  let z₂ : Plane := (r * Real.cos θ₂, r * Real.sin θ₂)
  have hH_center : ∀ θ : ℝ, Real.cos (k * θ - φ₀) = Real.cos α → Real.sin (k * θ - φ₀) = Real.sin α →
      ∃ z_sol ∈ Metric.closedBall (r * Real.cos θ, r * Real.sin θ) (c_step * r),
        (y z_sol, x z_sol) = w := by
    intro θ hct hst
    let zc : Plane := (r * Real.cos θ, r * Real.sin θ)
    have hzc_norm : ‖zc‖ ≤ r := by
      simp only [zc, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_mul, abs_of_pos hr_pos]
      exact ⟨mul_le_of_le_one_right hr_pos.le (Real.abs_cos_le_one _),
             mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one _)⟩
    have hHzc : (P zc, Q zc) = w := by
      have hp := hpolar r θ hr_pos.le
      ext
      · change P zc = w.1
        rw [hp.2, hst, hsin_α]
        have h1 : -c_amp * r ^ k = -ρ := by linarith only [hr_pow]
        rw [h1]; field_simp [hρ_pos.ne']
      · change Q zc = w.2
        rw [hp.1, hct, hcos_α, hr_pow, mul_div_cancel₀ _ hρ_pos.ne']
    exact banach_center_solution hk_ge2 hc_pos hr₁_lt hr_iso_le hC_val_nn hC_der_nn hL_H_nn
      hc_step_pos hc_step_le_1 hc_step_le_L hr_pos (by linarith only [hr_lt_ban, hr_ban_iso])
      (hr_lt_ban.le.trans hr_ban_der) (hr_lt_ban.le.trans hr_ban_val)
      hy_bal hx_bal hCR hpa_hom hL_H hVal hDer hzc_norm hHzc (hgradP_sq r θ hr_pos)
  have hk_ne0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨v₁, hv₁B, hFv₁⟩ := hH_center θ₁
    (by congr 1; simp only [θ₁]; field_simp [hk_ne0]; ring)
    (by congr 1; simp only [θ₁]; field_simp [hk_ne0]; ring)
  obtain ⟨v₂, hv₂B, hFv₂⟩ := hH_center θ₂
    (by rw [show (k : ℝ) * θ₂ - φ₀ = α + 2 * π by simp only [θ₂]; field_simp [hk_ne0]; ring, Real.cos_add_two_pi])
    (by rw [show (k : ℝ) * θ₂ - φ₀ = α + 2 * π by simp only [θ₂]; field_simp [hk_ne0]; ring, Real.sin_add_two_pi])
  have hv_in_iso : ∀ {z_c v : Plane}, ‖z_c‖ ≤ r → v ∈ Metric.closedBall z_c (c_step * r) →
      v ∈ Metric.ball (0 : Plane) r_iso := by
    intro z_c v hzc hv
    have hd : ‖v - z_c‖ ≤ c_step * r := by simpa [dist_eq_norm] using hv
    have hcr : c_step * r ≤ r := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hc_step_le_1 hr_pos.le
    have hv_le : ‖v‖ ≤ 2 * r := by
      calc ‖v‖ = ‖(v - z_c) + z_c‖ := by abel_nf
        _ ≤ ‖v - z_c‖ + ‖z_c‖ := norm_add_le _ _
        _ ≤ c_step * r + r := add_le_add hd hzc
        _ ≤ 2 * r := by linarith only [hcr]
    change dist v 0 < r_iso
    rw [dist_zero_right]
    linarith only [hv_le, hr_lt_ban, hr_ban_iso]
  have hz₁_norm : ‖z₁‖ ≤ r := by
    simp only [z₁, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_mul, abs_of_pos hr_pos]
    exact ⟨mul_le_of_le_one_right hr_pos.le (Real.abs_cos_le_one _),
           mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one _)⟩
  have hz₂_norm : ‖z₂‖ ≤ r := by
    simp only [z₂, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_mul, abs_of_pos hr_pos]
    exact ⟨mul_le_of_le_one_right hr_pos.le (Real.abs_cos_le_one _),
           mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one _)⟩
  have hsep : (2 * r) / (k : ℝ) ≤ Real.sqrt ((z₁.1 - z₂.1) ^ 2 + (z₁.2 - z₂.2) ^ 2) := by
    have hdiff_sq : (z₁.1 - z₂.1) ^ 2 + (z₁.2 - z₂.2) ^ 2 =
        (2 * r * Real.sin (π / k)) ^ 2 := by
      have hangle : θ₂ - θ₁ = 2 * (π / k) := by simp only [θ₁, θ₂]; field_simp [hk_ne0]; ring
      have hcos_sub : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin (π / k) ^ 2 := by
        rw [hangle, Real.cos_two_mul, show Real.cos (π / k) ^ 2 = 1 - Real.sin (π / k) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (π / k)]]
        ring
      have hcos_expand : Real.cos (θ₂ - θ₁) = Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ :=
        Real.cos_sub θ₂ θ₁
      have hsc1 := Real.sin_sq_add_cos_sq θ₁
      have hsc2 := Real.sin_sq_add_cos_sq θ₂
      dsimp only [z₁, z₂]
      linear_combination r ^ 2 * hsc1 + r ^ 2 * hsc2 + 2 * r ^ 2 * hcos_expand - 2 * r ^ 2 * hcos_sub
    have hsin_lb : (2 / π) * (π / k) ≤ Real.sin (π / k) := by
      have hpi_le : π / k ≤ π / 2 := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk2
      exact Real.mul_le_sin (div_nonneg Real.pi_pos.le (by positivity)) hpi_le
    have hsin_ge : 2 / (k : ℝ) ≤ Real.sin (π / k) := by
      have heq : (2 / π) * (π / k) = 2 / (k : ℝ) := by field_simp [Real.pi_pos.ne', hk_ne0]
      linarith only [hsin_lb, heq]
    have hsin_nn : 0 ≤ Real.sin (π / k) := le_trans (by positivity) hsin_ge
    rw [hdiff_sq, Real.sqrt_sq (by positivity)]
    have : 2 * r * (2 / (k : ℝ)) ≤ 2 * r * Real.sin (π / k) :=
      mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    have hge2 : (2 * r) / (k : ℝ) ≤ 2 * r * (2 / (k : ℝ)) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith only [hr_pos]) (by positivity)
    exact hge2.trans this
  have hdist_z : r / (k : ℝ) < dist z₁ z₂ := by
    have hsq_strict : (z₁.1 - z₂.1) ^ 2 + (z₁.2 - z₂.2) ^ 2 ≤ 2 * ‖z₁ - z₂‖ ^ 2 := by
      have h1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
      have h2 : |z₁.2 - z₂.2| ≤ ‖z₁ - z₂‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (z₁ - z₂)
      have hs1 : (z₁.1 - z₂.1) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (z₁.1 - z₂.1), norm_nonneg (z₁ - z₂), h1]) h1
      have hs2 : (z₁.2 - z₂.2) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (z₁.2 - z₂.2), norm_nonneg (z₁ - z₂), h2]) h2
      linarith only [hs1, hs2]
    have hsq_lb : ((2 * r) / (k : ℝ)) ^ 2 ≤ (z₁.1 - z₂.1) ^ 2 + (z₁.2 - z₂.2) ^ 2 := by
      have h1 := sq_le_sq' (by linarith only [Real.sqrt_nonneg ((z₁.1 - z₂.1) ^ 2 + (z₁.2 - z₂.2) ^ 2), hsep,
        show (0 : ℝ) ≤ (2 * r) / (k : ℝ) by positivity]) hsep
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hlt_sq : (r / (k : ℝ)) ^ 2 < ‖z₁ - z₂‖ ^ 2 := by
      have h4 : ((2 * r) / (k : ℝ)) ^ 2 = 4 * (r / (k : ℝ)) ^ 2 := by ring
      have hpos_rk : 0 < (r / (k : ℝ)) ^ 2 := by positivity
      linarith only [hsq_lb, hsq_strict, h4, hpos_rk]
    rw [dist_eq_norm]
    nlinarith only [hlt_sq, norm_nonneg (z₁ - z₂), show (0 : ℝ) ≤ r / (k : ℝ) by positivity]
  have hv_ne : v₁ ≠ v₂ := by
    intro heq
    subst heq
    have h1 : dist v₁ z₁ ≤ c_step * r := by simpa using hv₁B
    have h2 : dist v₁ z₂ ≤ c_step * r := by simpa using hv₂B
    have htri : dist z₁ z₂ ≤ 2 * (c_step * r) := by
      linarith only [dist_triangle z₁ v₁ z₂, dist_comm z₁ v₁, h1, h2]
    have hle : 2 * (c_step * r) ≤ r / (2 * (k : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hc_step_le_4k hr_pos.le
      linarith only [this, show 2 * (1 / (4 * (k : ℝ)) * r) = r / (2 * (k : ℝ)) by ring]
    have hlt2 : r / (2 * (k : ℝ)) < r / (k : ℝ) := by
      have hpos_rk : 0 < r / (k : ℝ) := div_pos hr_pos (by positivity)
      linarith only [hpos_rk, show r / (2 * (k : ℝ)) = (r / (k : ℝ)) / 2 by ring]
    linarith only [hdist_z, htri, hle, hlt2]
  exact ⟨v₁, hv_in_iso hz₁_norm hv₁B, v₂, hv_in_iso hz₂_norm hv₂B, hv_ne, hFv₁, hFv₂⟩

/-- Normalized version at `0` with `q 0 = 1`, `σ = 1`, `y 0 = x 0 = 0`, `fderiv y 0 = 0`. -/
private theorem normalized_critical_point_const_or_isolated_mult_two {U : Set Plane} (hU : IsOpen U)
    (h0 : (0 : Plane) ∈ U)
    {q : Plane → WeylMap.BaseMat}
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, WeylMap.IsPosDef2 (q z))
    (hq0 : q 0 = 1)
    {y x : Plane → ℝ}
    (hy_sm : ContDiffOn ℝ ∞ y U) (hx_sm : ContDiffOn ℝ ∞ x U)
    (hhodge : ∀ z ∈ U, ∀ a : Fin 2, WeylMap.partialP a x z = WeylMap.hodgeStar q y z a)
    (hy0 : y 0 = 0) (hx0 : x 0 = 0)
    (hcrit : fderiv ℝ y 0 = 0) :
    (∃ r > 0, Metric.ball (0 : Plane) r ⊆ U ∧
      ∀ z ∈ Metric.ball (0 : Plane) r, y z = 0 ∧ x z = 0) ∨
    (∃ r > 0, Metric.ball (0 : Plane) r ⊆ U ∧
      (∀ z ∈ Metric.ball (0 : Plane) r, z ≠ 0 → fderiv ℝ y z ≠ 0) ∧
      ∃ δ > 0, ∀ w ∈ Metric.ball (0 : Plane) δ, w ≠ 0 →
        ∃ z₁ ∈ Metric.ball (0 : Plane) r, ∃ z₂ ∈ Metric.ball (0 : Plane) r,
          z₁ ≠ z₂ ∧ (y z₁, x z₁) = w ∧ (y z₂, x z₂) = w) := by
  by_cases hinf : ∀ k : ℕ, iteratedFDeriv ℝ k y 0 = 0 ∧ iteratedFDeriv ℝ k x 0 = 0
  · left
    exact unique_continuation_of_infinite_vanishing hU h0 hq_sm hq_pos hq0 hy_sm hx_sm hhodge
      (fun k => (hinf k).1) (fun k => (hinf k).2)
  · right
    push Not at hinf
    have hex : ∃ k : ℕ, iteratedFDeriv ℝ k y 0 ≠ 0 ∨ iteratedFDeriv ℝ k x 0 ≠ 0 := by
      obtain ⟨k, hk⟩ := hinf
      by_cases hyk : iteratedFDeriv ℝ k y 0 = 0
      · exact ⟨k, Or.inr (hk hyk)⟩
      · exact ⟨k, Or.inl hyk⟩
    classical
    let k : ℕ := Nat.find hex
    have hk_ne : iteratedFDeriv ℝ k y 0 ≠ 0 ∨ iteratedFDeriv ℝ k x 0 ≠ 0 := Nat.find_spec hex
    have hk_min : ∀ j < k, iteratedFDeriv ℝ j y 0 = 0 ∧ iteratedFDeriv ℝ j x 0 = 0 := by
      intro j hj
      have hnot := Nat.find_min hex hj
      push Not at hnot
      exact hnot
    -- Check `k ≥ 2` since `y 0 = x 0 = 0` and `fderiv y 0 = fderiv x 0 = 0`
    have hfx0 : fderiv ℝ x 0 = 0 := by
      have hpa : ∀ a : Fin 2, WeylMap.partialP a x 0 = 0 := by
        intro a
        rw [hhodge 0 h0 a]
        unfold WeylMap.hodgeStar
        have hp0 : WeylMap.partialP 0 y 0 = 0 := by change fderiv ℝ y 0 (planeBasis 0) = 0; rw [hcrit]; rfl
        have hp1 : WeylMap.partialP 1 y 0 = 0 := by change fderiv ℝ y 0 (planeBasis 1) = 0; rw [hcrit]; rfl
        fin_cases a <;> simp [hp0, hp1]
      apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
      have hs : (u₁, u₂) = u₁ • planeBasis 0 + u₂ • planeBasis 1 := by ext <;> simp [planeBasis]
      conv_lhs => rw [hs]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h0' : fderiv ℝ x 0 (planeBasis 0) = 0 := hpa 0
      have h1' : fderiv ℝ x 0 (planeBasis 1) = 0 := hpa 1
      simp [h0', h1']
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with hk0 | hk1
      · rw [hk0] at hk_ne
        have hy_z : iteratedFDeriv ℝ 0 y 0 = 0 := by ext m; simp [iteratedFDeriv_zero_apply, hy0]
        have hx_z : iteratedFDeriv ℝ 0 x 0 = 0 := by ext m; simp [iteratedFDeriv_zero_apply, hx0]
        exact hk_ne.elim (fun h => h hy_z) (fun h => h hx_z)
      · rw [hk1] at hk_ne
        have hy_z : iteratedFDeriv ℝ 1 y 0 = 0 := by
          ext m; rw [iteratedFDeriv_one_apply, hcrit]; rfl
        have hx_z : iteratedFDeriv ℝ 1 x 0 = 0 := by
          ext m; rw [iteratedFDeriv_one_apply, hfx0]; rfl
        exact hk_ne.elim (fun h => h hy_z) (fun h => h hx_z)
    -- Open ball `Metric.ball 0 r₀ ⊆ U`
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU 0 h0
    let r₁ := r₀ / 2
    have hr₁_pos : 0 < r₁ := half_pos hr₀
    have hr₁_lt : r₁ < r₀ := half_lt_self hr₀
    have hy_bal : ContDiffOn ℝ ∞ y (Metric.ball 0 r₀) := hy_sm.mono hr₀_sub
    have hx_bal : ContDiffOn ℝ ∞ x (Metric.ball 0 r₀) := hx_sm.mono hr₀_sub
    have hy_at0 : ContDiffAt ℝ ∞ y 0 := hy_sm.contDiffAt (hU.mem_nhds h0)
    have hx_at0 : ContDiffAt ℝ ∞ x 0 := hx_sm.contDiffAt (hU.mem_nhds h0)
    let P : Plane → ℝ := taylorTerm k y
    let Q : Plane → ℝ := taylorTerm k x
    have hP_sm : ContDiff ℝ ∞ P := contDiff_taylorTerm k y
    have hQ_sm : ContDiff ℝ ∞ Q := contDiff_taylorTerm k x
    have hP_hom : ∀ t v, P (t • v) = t ^ k * P v := taylorTerm_smul k y
    have hQ_hom : ∀ t v, Q (t • v) = t ^ k * Q v := taylorTerm_smul k x
    -- Taylor remainder bounds for `(y - P, x - Q)` and first partials on `closedBall 0 r₁`
    obtain ⟨Cy, hCy_nn, hCy⟩ := norm_pow_bound_of_vanishing_order hr₀
      (hy_bal.sub hP_sm.contDiffOn) (k + 1)
      (fun j hj => iteratedFDeriv_sub_taylorTerm_eq_zero k hy_at0 (fun i hi => (hk_min i hi).1) j (Nat.lt_succ_iff.mp hj))
      hr₁_pos hr₁_lt
    obtain ⟨Cx, hCx_nn, hCx⟩ := norm_pow_bound_of_vanishing_order hr₀
      (hx_bal.sub hQ_sm.contDiffOn) (k + 1)
      (fun j hj => iteratedFDeriv_sub_taylorTerm_eq_zero k hx_at0 (fun i hi => (hk_min i hi).2) j (Nat.lt_succ_iff.mp hj))
      hr₁_pos hr₁_lt
    have hpart_rem : ∀ {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 r₀))
        (hvan : ∀ j < k, iteratedFDeriv ℝ j f 0 = 0) (a : Fin 2),
        ∃ C ≥ 0, ∀ v ∈ Metric.closedBall (0 : Plane) r₁,
          |WeylMap.partialP a f v - WeylMap.partialP a (taylorTerm k f) v| ≤ C * ‖v‖ ^ k := by
      intro f hf hvan a
      have hf0 : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
      have hpa_bal : ContDiffOn ℝ ∞ (WeylMap.partialP a f) (Metric.ball 0 r₀) := by
        intro z hz
        have hfd := (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
        have hcomp := hfd.clm_apply (contDiffAt_const (c := planeBasis a))
        refine hcomp.contDiffWithinAt.congr (fun w _ => ?_) ?_ <;> (fin_cases a <;> rfl)
      have hpa_van : ∀ j < k - 1, iteratedFDeriv ℝ j (WeylMap.partialP a f) 0 = 0 := by
        intro j hj
        have hfun : WeylMap.partialP a f = (ContinuousLinearMap.apply ℝ ℝ (planeBasis a)) ∘ (fderiv ℝ f) := by
          funext z; fin_cases a <;> rfl
        rw [hfun]
        have hcd : ContDiffAt ℝ ∞ (fderiv ℝ f) 0 := hf0.fderiv_right (m := ∞) (by simp)
        rw [(ContinuousLinearMap.apply ℝ ℝ (planeBasis a)).iteratedFDeriv_comp_left hcd (by simp)]
        ext m
        simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousLinearMap.apply_apply, _root_.zero_apply]
        have hconn : iteratedFDeriv ℝ j (fderiv ℝ f) 0 m (planeBasis a) =
            iteratedFDeriv ℝ (j + 1) f 0 (Fin.snoc m (planeBasis a)) := by
          rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
        rw [hconn, hvan (j + 1) (by omega)]; rfl
      have hpa_eq : WeylMap.partialP a (taylorTerm k f) = taylorTerm (k - 1) (WeylMap.partialP a f) := by
        funext v
        have hks : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hks]
        exact partialP_taylorTerm_succ (k - 1) hf0 a v
      rw [hpa_eq]
      have hk_eq : (k - 1) + 1 = k := by omega
      obtain ⟨C, hC_nn, hC⟩ := norm_pow_bound_of_vanishing_order hr₀
        (hpa_bal.sub (contDiff_taylorTerm (k - 1) (WeylMap.partialP a f)).contDiffOn) k
        (fun j hj => iteratedFDeriv_sub_taylorTerm_eq_zero (k - 1)
          (hpa_bal.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))) hpa_van j (by omega))
        hr₁_pos hr₁_lt
      exact ⟨C, hC_nn, hC⟩
    obtain ⟨Cy0, hCy0_nn, hCy0⟩ := hpart_rem hy_bal (fun j hj => (hk_min j hj).1) 0
    obtain ⟨Cy1, hCy1_nn, hCy1⟩ := hpart_rem hy_bal (fun j hj => (hk_min j hj).1) 1
    obtain ⟨Cx0, hCx0_nn, hCx0⟩ := hpart_rem hx_bal (fun j hj => (hk_min j hj).2) 0
    obtain ⟨Cx1, hCx1_nn, hCx1⟩ := hpart_rem hx_bal (fun j hj => (hk_min j hj).2) 1
    -- Homogeneity of `partialP a P` and `partialP a Q` of degree `k - 1`
    have hpa_hom : ∀ (f : Plane → ℝ) (hf0 : ContDiffAt ℝ ∞ f 0) (a : Fin 2) (t : ℝ) (v : Plane),
        WeylMap.partialP a (taylorTerm k f) (t • v) = t ^ (k - 1) * WeylMap.partialP a (taylorTerm k f) v := by
      intro f hf0 a t v
      have hks : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hks]
      conv_rhs => rw [hks]
      rw [partialP_taylorTerm_succ (k - 1) hf0 a, partialP_taylorTerm_succ (k - 1) hf0 a]
      exact taylorTerm_smul (k - 1) (WeylMap.partialP a f) t v
    -- Flat Cauchy–Riemann equations for `(P, Q)` by dividing `dx = *_q dy` at `t • v` by `t^(k-1)`
    have hCR : ∀ v : Plane,
        WeylMap.partialP 0 Q v = -WeylMap.partialP 1 P v ∧
        WeylMap.partialP 1 Q v = WeylMap.partialP 0 P v := by
      intro v
      have htend_part : ∀ (f : Plane → ℝ) (hf0 : ContDiffAt ℝ ∞ f 0) (a : Fin 2) (C : ℝ),
          (∀ z ∈ Metric.closedBall (0 : Plane) r₁,
            |WeylMap.partialP a f z - WeylMap.partialP a (taylorTerm k f) z| ≤ C * ‖z‖ ^ k) →
          Tendsto (fun t : ℝ => (WeylMap.partialP a f (t • v)) / t ^ (k - 1))
            (𝓝[>] (0 : ℝ)) (𝓝 (WeylMap.partialP a (taylorTerm k f) v)) := by
        intro f hf0 a C hC
        have hdiff_tend : Tendsto (fun t : ℝ =>
            (WeylMap.partialP a f (t • v)) / t ^ (k - 1) - WeylMap.partialP a (taylorTerm k f) v)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          refine squeeze_zero_norm' ?_
            (by simpa using ((continuous_const (y := |C| * ‖v‖ ^ k)).mul continuous_id).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
          have hmem : Ioo (0 : ℝ) (r₁ / (‖v‖ + 1)) ∈ 𝓝[>] (0 : ℝ) :=
            Ioo_mem_nhdsGT (div_pos hr₁_pos (by positivity))
          filter_upwards [hmem] with t ⟨ht_pos, ht_lt⟩
          have htv_mem : t • v ∈ Metric.closedBall (0 : Plane) r₁ := by
            have h1 : ‖t • v‖ ≤ r₁ := by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
              have hlt : t * (‖v‖ + 1) < r₁ := (lt_div_iff₀ (by positivity)).mp ht_lt
              nlinarith [norm_nonneg v]
            simpa using h1
          have hpow_ne : t ^ (k - 1) ≠ 0 := pow_ne_zero _ ht_pos.ne'
          have heq : WeylMap.partialP a f (t • v) / t ^ (k - 1) - WeylMap.partialP a (taylorTerm k f) v =
              (WeylMap.partialP a f (t • v) - WeylMap.partialP a (taylorTerm k f) (t • v)) / t ^ (k - 1) := by
            rw [hpa_hom f hf0 a t v, sub_div, mul_div_cancel_left₀ _ hpow_ne]
          rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (pow_pos ht_pos _)]
          have hbd := hC (t • v) htv_mem
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hbd
          have hks : k = (k - 1) + 1 := by omega
          have hdiv : C * (t ^ k * ‖v‖ ^ k) / t ^ (k - 1) ≤ |C| * ‖v‖ ^ k * t := by
            have h1 : C * (t ^ k * ‖v‖ ^ k) ≤ |C| * (t ^ k * ‖v‖ ^ k) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
            calc C * (t ^ k * ‖v‖ ^ k) / t ^ (k - 1)
                ≤ |C| * (t ^ k * ‖v‖ ^ k) / t ^ (k - 1) := div_le_div_of_nonneg_right h1 (by positivity)
              _ = |C| * ‖v‖ ^ k * (t ^ k / t ^ (k - 1)) := by ring
              _ = |C| * ‖v‖ ^ k * t := by
                  have ht_div : t ^ k / t ^ (k - 1) = t := by
                    have htp : t ^ k = t ^ (k - 1) * t := by
                      calc t ^ k = t ^ ((k - 1) + 1) := congrArg (t ^ ·) hks
                        _ = t ^ (k - 1) * t := pow_succ t (k - 1)
                    rw [htp, mul_div_cancel_left₀ _ hpow_ne]
                  rw [ht_div]
          exact (div_le_div_of_nonneg_right hbd (by positivity)).trans hdiv
        simpa using hdiff_tend.add_const (WeylMap.partialP a (taylorTerm k f) v)
      have ht_x0 := htend_part x hx_at0 0 Cx0 hCx0
      have ht_x1 := htend_part x hx_at0 1 Cx1 hCx1
      have ht_y0 := htend_part y hy_at0 0 Cy0 hCy0
      have ht_y1 := htend_part y hy_at0 1 Cy1 hCy1
      have hq_cont : ∀ a b : Fin 2, Tendsto (fun t : ℝ => q (t • v) a b) (𝓝[>] (0 : ℝ)) (𝓝 (q 0 a b)) := by
        intro a b
        have h1 : ContinuousAt (fun z => q z a b) 0 := (hq_sm a b).continuousOn.continuousAt (hU.mem_nhds h0)
        have hline0 : Tendsto (fun t : ℝ => t • v) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • v)) :=
          ((continuous_id.smul (continuous_const (y := v))).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        have hline : Tendsto (fun t : ℝ => t • v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using hline0
        exact h1.tendsto.comp hline
      have hdet_tend : Tendsto (fun t : ℝ => (q (t • v)).det) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h1 := ((hq_cont 0 0).mul (hq_cont 1 1)).sub ((hq_cont 0 1).mul (hq_cont 1 0))
        simpa [Matrix.det_fin_two, hq0] using h1
      have hsqrt_tend : Tendsto (fun t : ℝ => Real.sqrt (q (t • v)).det) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h1 := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hdet_tend
        simpa [Function.comp_def] using h1
      have hev_hodge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          WeylMap.partialP 0 x (t • v) / t ^ (k - 1) =
            Real.sqrt (q (t • v)).det *
              ((q (t • v) 0 1 / (q (t • v)).det) * (WeylMap.partialP 0 y (t • v) / t ^ (k - 1)) -
               (q (t • v) 0 0 / (q (t • v)).det) * (WeylMap.partialP 1 y (t • v) / t ^ (k - 1))) ∧
          WeylMap.partialP 1 x (t • v) / t ^ (k - 1) =
            Real.sqrt (q (t • v)).det *
              ((q (t • v) 1 1 / (q (t • v)).det) * (WeylMap.partialP 0 y (t • v) / t ^ (k - 1)) -
               (q (t • v) 0 1 / (q (t • v)).det) * (WeylMap.partialP 1 y (t • v) / t ^ (k - 1))) := by
        have hmem : Ioo (0 : ℝ) (r₁ / (‖v‖ + 1)) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (div_pos hr₁_pos (by positivity))
        filter_upwards [hmem] with t ⟨ht_pos, ht_lt⟩
        have htv_U : t • v ∈ U := by
          apply hr₀_sub
          change dist (t • v) 0 < r₀
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
          have hlt : t * (‖v‖ + 1) < r₁ := (lt_div_iff₀ (by positivity)).mp ht_lt
          nlinarith [norm_nonneg v]
        have hqp := hq_pos (t • v) htv_U
        have h0' := hhodge (t • v) htv_U 0
        have h1' := hhodge (t • v) htv_U 1
        unfold WeylMap.hodgeStar at h0' h1'
        rw [hqp.inv_entry_10, hqp.inv_entry_11] at h0'
        rw [hqp.inv_entry_00, hqp.inv_entry_01] at h1'
        constructor
        · rw [h0']; ring
        · rw [h1']; ring
      have hrhs0 : Tendsto (fun t : ℝ =>
          Real.sqrt (q (t • v)).det *
            ((q (t • v) 0 1 / (q (t • v)).det) * (WeylMap.partialP 0 y (t • v) / t ^ (k - 1)) -
             (q (t • v) 0 0 / (q (t • v)).det) * (WeylMap.partialP 1 y (t • v) / t ^ (k - 1))))
          (𝓝[>] (0 : ℝ)) (𝓝 (-WeylMap.partialP 1 P v)) := by
        have h := hsqrt_tend.mul
          ((((hq_cont 0 1).div hdet_tend one_ne_zero).mul ht_y0).sub
           (((hq_cont 0 0).div hdet_tend one_ne_zero).mul ht_y1))
        simpa [hq0] using h
      have hrhs1 : Tendsto (fun t : ℝ =>
          Real.sqrt (q (t • v)).det *
            ((q (t • v) 1 1 / (q (t • v)).det) * (WeylMap.partialP 0 y (t • v) / t ^ (k - 1)) -
             (q (t • v) 0 1 / (q (t • v)).det) * (WeylMap.partialP 1 y (t • v) / t ^ (k - 1))))
          (𝓝[>] (0 : ℝ)) (𝓝 (WeylMap.partialP 0 P v)) := by
        have h := hsqrt_tend.mul
          ((((hq_cont 1 1).div hdet_tend one_ne_zero).mul ht_y0).sub
           (((hq_cont 0 1).div hdet_tend one_ne_zero).mul ht_y1))
        simpa [hq0] using h
      exact ⟨tendsto_nhds_unique ht_x0 (hrhs0.congr' (hev_hodge.mono fun _ h => h.1.symm)),
             tendsto_nhds_unique ht_x1 (hrhs1.congr' (hev_hodge.mono fun _ h => h.2.symm))⟩
    -- Nonvanishing of `(P, Q)` from `hk_ne`
    have hPQ_ne : (∃ v, P v ≠ 0) ∨ (∃ v, Q v ≠ 0) := by
      by_contra hall
      push Not at hall
      have hy_z := iteratedFDeriv_eq_zero_of_taylorTerm_zero hy_at0 (fun j hj => (hk_min j hj).1) hall.1
      have hx_z := iteratedFDeriv_eq_zero_of_taylorTerm_zero hx_at0 (fun j hj => (hk_min j hj).2) hall.2
      exact hk_ne.elim (fun h => h hy_z) (fun h => h hx_z)
    obtain ⟨c_amp, φ₀, hc_pos, hpolar⟩ :=
      homogeneous_cauchy_riemann_polar hk_ge2 hP_sm hQ_sm hP_hom hQ_hom
        (fun v => (hCR v).1) (fun v => (hCR v).2) hPQ_ne
    -- Gradient norm identity `(∂_0 P v)^2 + (∂_1 P v)^2 = (k * c_amp)^2 * (v.1^2 + v.2^2)^(k-1)`
    have hgradP_sq : ∀ r θ, 0 < r →
        WeylMap.partialP 0 P (r * Real.cos θ, r * Real.sin θ) ^ 2 +
        WeylMap.partialP 1 P (r * Real.cos θ, r * Real.sin θ) ^ 2 =
        (k * c_amp * r ^ (k - 1)) ^ 2 := by
      intro r θ hr
      let p : Plane := (r * Real.cos θ, r * Real.sin θ)
      have hdP := (hP_sm.differentiable (by simp) p).hasFDerivAt
      have hr_d : HasDerivAt (fun s => P (s * Real.cos θ, s * Real.sin θ))
          (Real.cos θ * WeylMap.partialP 0 P p + Real.sin θ * WeylMap.partialP 1 P p) r := by
        have hline : HasDerivAt (fun s => (s * Real.cos θ, s * Real.sin θ)) (Real.cos θ, Real.sin θ) r :=
          hasDerivAt_prodMk (by simpa using (hasDerivAt_id' r).mul_const (Real.cos θ))
            (by simpa using (hasDerivAt_id' r).mul_const (Real.sin θ))
        have hcomp := hdP.comp_hasDerivAt r hline
        have hs : (Real.cos θ, Real.sin θ) = Real.cos θ • planeBasis 0 + Real.sin θ • planeBasis 1 := by
          ext <;> simp [planeBasis]
        rw [hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hcomp
        exact hcomp
      have hr_d2 : HasDerivAt (fun s => P (s * Real.cos θ, s * Real.sin θ))
          (-c_amp * ((k : ℝ) * r ^ (k - 1)) * Real.sin (k * θ - φ₀)) r := by
        have hev : (fun s => P (s * Real.cos θ, s * Real.sin θ)) =ᶠ[𝓝 r]
            fun s => -c_amp * s ^ k * Real.sin (k * θ - φ₀) := by
          filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
          exact (hpolar s θ (le_of_lt hs)).2
        have h1 := ((hasDerivAt_pow k r).const_mul (-c_amp)).mul_const (Real.sin (k * θ - φ₀))
        exact h1.congr_of_eventuallyEq hev
      have hθ_d : HasDerivAt (fun α => P (r * Real.cos α, r * Real.sin α))
          (-r * Real.sin θ * WeylMap.partialP 0 P p + r * Real.cos θ * WeylMap.partialP 1 P p) θ := by
        have hcir : HasDerivAt (fun α => (r * Real.cos α, r * Real.sin α))
            (-r * Real.sin θ, r * Real.cos θ) θ :=
          hasDerivAt_prodMk (by have := (Real.hasDerivAt_cos θ).const_mul r; convert this using 1; ring)
            ((Real.hasDerivAt_sin θ).const_mul r)
        have hcomp := hdP.comp_hasDerivAt θ hcir
        have hs : (-r * Real.sin θ, r * Real.cos θ) =
            (-r * Real.sin θ) • planeBasis 0 + (r * Real.cos θ) • planeBasis 1 := by
          ext <;> simp [planeBasis]
        rw [hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hcomp
        exact hcomp
      have hθ_d2 : HasDerivAt (fun α => P (r * Real.cos α, r * Real.sin α))
          (-c_amp * r ^ k * (Real.cos (k * θ - φ₀) * k)) θ := by
        have heq : (fun α => P (r * Real.cos α, r * Real.sin α)) =
            fun α => -c_amp * r ^ k * Real.sin (k * α - φ₀) :=
          funext fun α => (hpolar r α hr.le).2
        rw [heq]
        have hinner : HasDerivAt (fun α : ℝ => (k : ℝ) * α - φ₀) (k : ℝ) θ := by
          simpa using ((hasDerivAt_id' θ).const_mul (k : ℝ)).sub_const φ₀
        exact ((Real.hasDerivAt_sin _).comp θ hinner).const_mul (-c_amp * r ^ k)
      have hradial := hr_d.unique hr_d2
      have hang := hθ_d.unique hθ_d2
      have hang_div : -Real.sin θ * WeylMap.partialP 0 P p + Real.cos θ * WeylMap.partialP 1 P p =
          -k * c_amp * r ^ (k - 1) * Real.cos (k * θ - φ₀) := by
        have hks : k = (k - 1) + 1 := by omega
        have h1 : r * (-Real.sin θ * WeylMap.partialP 0 P p + Real.cos θ * WeylMap.partialP 1 P p) =
            r * (-k * c_amp * r ^ (k - 1) * Real.cos (k * θ - φ₀)) := by
          have hrk : r ^ k = r * r ^ (k - 1) := by conv_lhs => rw [hks, pow_succ'];
          rw [hrk] at hang
          linear_combination hang
        exact mul_left_cancel₀ hr.ne' h1
      have hsc1 := Real.sin_sq_add_cos_sq θ
      have hsc2 := Real.sin_sq_add_cos_sq (k * θ - φ₀)
      have hlhs : (Real.cos θ * WeylMap.partialP 0 P p + Real.sin θ * WeylMap.partialP 1 P p) ^ 2 +
          (-Real.sin θ * WeylMap.partialP 0 P p + Real.cos θ * WeylMap.partialP 1 P p) ^ 2 =
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
            (WeylMap.partialP 0 P p ^ 2 + WeylMap.partialP 1 P p ^ 2) := by ring
      rw [hsc1, one_mul, hradial, hang_div] at hlhs
      have hrhs : (-c_amp * (k * r ^ (k - 1)) * Real.sin (k * θ - φ₀)) ^ 2 +
          (-k * c_amp * r ^ (k - 1) * Real.cos (k * θ - φ₀)) ^ 2 =
          (Real.sin (k * θ - φ₀) ^ 2 + Real.cos (k * θ - φ₀) ^ 2) *
            (k * c_amp * r ^ (k - 1)) ^ 2 := by ring
      rw [hsc2, one_mul] at hrhs
      linarith
    -- Lipschitz constant `L_H` for `∂_a P` and `∂_a Q` on the fixed ball `closedBall 0 2`
    have hpartP_lip : ∃ L_H : ℝ, 0 ≤ L_H ∧
        ∀ a : Fin 2, ∀ u₁ ∈ Metric.closedBall (0 : Plane) 2, ∀ u₂ ∈ Metric.closedBall (0 : Plane) 2,
          |WeylMap.partialP a P u₁ - WeylMap.partialP a P u₂| ≤ L_H * ‖u₁ - u₂‖ := by
      have hsm_a : ∀ a : Fin 2, ContDiff ℝ ∞ (WeylMap.partialP a P) := by
        intro a
        have h1 := (hP_sm.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := planeBasis a))
        have heq : WeylMap.partialP a P = fun z => fderiv ℝ P z (planeBasis a) := by
          funext z; fin_cases a <;> rfl
        rwa [heq]
      have hbd_a : ∀ a : Fin 2, ∃ L ≥ 0,
          ∀ u₁ ∈ Metric.closedBall (0 : Plane) 2, ∀ u₂ ∈ Metric.closedBall (0 : Plane) 2,
            |WeylMap.partialP a P u₁ - WeylMap.partialP a P u₂| ≤ L * ‖u₁ - u₂‖ := by
        intro a
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) 2).exists_bound_of_continuousOn
          ((hsm_a a).fderiv_right (m := ∞) (by simp)).continuous.continuousOn
        refine ⟨max M 0, le_max_right _ _, fun u₁ hu₁ u₂ hu₂ => ?_⟩
        have h1 := (convex_closedBall (0 : Plane) 2).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => (hsm_a a).differentiable (by simp) z)
          (fun z hz => (hM z hz).trans (le_max_left M 0)) hu₂ hu₁
        simp only [Real.norm_eq_abs] at h1
        exact h1
      obtain ⟨L₀, hL₀_nn, hL₀⟩ := hbd_a 0
      obtain ⟨L₁, hL₁_nn, hL₁⟩ := hbd_a 1
      refine ⟨max L₀ L₁, le_trans hL₀_nn (le_max_left _ _), fun a u₁ hu₁ u₂ hu₂ => ?_⟩
      fin_cases a
      · exact (hL₀ u₁ hu₁ u₂ hu₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · exact (hL₁ u₁ hu₁ u₂ hu₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    obtain ⟨L_H, hL_H_nn, hL_H⟩ := hpartP_lip
    -- Choose isolation radius `r_iso ≤ r₁`
    let C_der : ℝ := max (max Cy0 Cy1) (max Cx0 Cx1)
    let C_val : ℝ := max Cy Cx
    have hC_der_nn : 0 ≤ C_der :=
      le_trans hCy0_nn (le_trans (le_max_left _ _) (le_max_left _ _))
    have hC_val_nn : 0 ≤ C_val := le_trans hCy_nn (le_max_left _ _)
    let r_iso : ℝ := min r₁ ((k * c_amp) / (4 * (C_der + 1)))
    have hr_iso_pos : 0 < r_iso := lt_min hr₁_pos (div_pos (by positivity) (by positivity))
    have hr_iso_le : r_iso ≤ r₁ := min_le_left _ _
    have hisol : ∀ z ∈ Metric.ball (0 : Plane) r_iso, z ≠ 0 → fderiv ℝ y z ≠ 0 := by
      intro z hz hz0
      let rz := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      have hsq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
        by_contra h
        have h1 : z.1 ^ 2 = 0 := by linarith only [h, sq_nonneg z.1, sq_nonneg z.2]
        have h2 : z.2 ^ 2 = 0 := by linarith only [h, sq_nonneg z.1, sq_nonneg z.2]
        exact hz0 (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
      have hrz : 0 < rz := Real.sqrt_pos.mpr hsq
      have hrz_sq : rz ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt hsq.le
      have hnorm_le_rz : ‖z‖ ≤ rz := by
        simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
        have h1 : |z.1| ^ 2 ≤ rz ^ 2 := by rw [sq_abs, hrz_sq]; linarith only [sq_nonneg z.2]
        have h2 : |z.2| ^ 2 ≤ rz ^ 2 := by rw [sq_abs, hrz_sq]; linarith only [sq_nonneg z.1]
        exact ⟨by nlinarith only [h1, abs_nonneg z.1, hrz], by nlinarith only [h2, abs_nonneg z.2, hrz]⟩
      let α := Real.arccos (z.1 / rz)
      let θ := if 0 ≤ z.2 then α else 2 * π - α
      have hz1 : z.1 / rz ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hrz, div_le_one hrz]
        have h1 : |z.1| ^ 2 ≤ rz ^ 2 := by rw [sq_abs, hrz_sq]; linarith only [sq_nonneg z.2]
        nlinarith only [h1, abs_nonneg z.1, hrz]
      have hcos : Real.cos θ = z.1 / rz := by
        simp only [θ]; split_ifs
        · exact Real.cos_arccos hz1.1 hz1.2
        · rw [Real.cos_two_pi_sub, Real.cos_arccos hz1.1 hz1.2]
      have hsin : Real.sin θ = z.2 / rz := by
        have hsα : Real.sin α = |z.2| / rz := by
          rw [Real.sin_arccos]
          have h1 : 1 - (z.1 / rz) ^ 2 = (|z.2| / rz) ^ 2 := by
            rw [div_pow, div_pow, sq_abs]; field_simp [hrz.ne']; linarith only [hrz_sq]
          rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg _) hrz.le)]
        simp only [θ]; split_ifs with h2
        · rw [hsα, abs_of_nonneg h2]
        · rw [Real.sin_two_pi_sub, hsα, abs_of_neg (not_le.mp h2), neg_div, neg_neg]
      have hz_pol : (rz * Real.cos θ, rz * Real.sin θ) = z := by
        ext <;> simp [hcos, hsin, mul_div_cancel₀ _ hrz.ne']
      have hgs := hgradP_sq rz θ hrz
      rw [hz_pol] at hgs
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hnorm_lt : ‖z‖ < r_iso := by simpa using hz
      have hz_cl : z ∈ Metric.closedBall (0 : Plane) r₁ := by
        simpa using (hnorm_lt.le.trans hr_iso_le)
      have hmaxP : (k : ℝ) * c_amp * ‖z‖ ^ (k - 1) / 2 ≤ max |WeylMap.partialP 0 P z| |WeylMap.partialP 1 P z| := by
        have hpow_ge : ‖z‖ ^ (k - 1) ≤ rz ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg _) hnorm_le_rz _
        have hkc_nn : 0 ≤ (k : ℝ) * c_amp := mul_nonneg (Nat.cast_nonneg k) hc_pos.le
        have hge : ((k : ℝ) * c_amp * ‖z‖ ^ (k - 1)) ^ 2 ≤
            WeylMap.partialP 0 P z ^ 2 + WeylMap.partialP 1 P z ^ 2 := by
          rw [hgs]
          exact pow_le_pow_left₀ (mul_nonneg hkc_nn (pow_nonneg (norm_nonneg _) _))
            (mul_le_mul_of_nonneg_left hpow_ge hkc_nn) 2
        generalize hM_eq : max |WeylMap.partialP 0 P z| |WeylMap.partialP 1 P z| = M
        have hM_nn : 0 ≤ M := hM_eq ▸ le_trans (abs_nonneg _) (le_max_left _ _)
        have h0' : WeylMap.partialP 0 P z ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_eq ▸ le_max_left _ _) 2
        have h1' : WeylMap.partialP 1 P z ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_eq ▸ le_max_right _ _) 2
        have h4M : (2 * M) ^ 2 = 4 * M ^ 2 := by ring
        have hsq_M : WeylMap.partialP 0 P z ^ 2 + WeylMap.partialP 1 P z ^ 2 ≤ (2 * M) ^ 2 := by
          linarith only [h0', h1', h4M, sq_nonneg M]
        have hsq_le : ((k : ℝ) * c_amp * ‖z‖ ^ (k - 1)) ^ 2 ≤ (2 * M) ^ 2 := hge.trans hsq_M
        have hlin : (k : ℝ) * c_amp * ‖z‖ ^ (k - 1) ≤ 2 * M := by
          by_contra hlt; push Not at hlt
          have h2M_nn : 0 ≤ 2 * M := mul_nonneg (by norm_num) hM_nn
          have hpow_lt := pow_lt_pow_left₀ hlt h2M_nn (by norm_num : 2 ≠ 0)
          linarith only [hpow_lt, hsq_le]
        linarith only [hlin]
      intro hfz
      have hp0 : WeylMap.partialP 0 y z = 0 := by change fderiv ℝ y z (planeBasis 0) = 0; rw [hfz]; rfl
      have hp1 : WeylMap.partialP 1 y z = 0 := by change fderiv ℝ y z (planeBasis 1) = 0; rw [hfz]; rfl
      have hznk : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
      have hb0 : |WeylMap.partialP 0 P z| ≤ C_der * ‖z‖ ^ k := by
        have := hCy0 z hz_cl; rw [hp0, zero_sub, abs_neg] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hznk)
      have hb1 : |WeylMap.partialP 1 P z| ≤ C_der * ‖z‖ ^ k := by
        have := hCy1 z hz_cl; rw [hp1, zero_sub, abs_neg] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hznk)
      have hcomb_raw : (k : ℝ) * c_amp * ‖z‖ ^ (k - 1) / 2 ≤ C_der * ‖z‖ ^ k :=
        hmaxP.trans (max_le hb0 hb1)
      have hks : k = (k - 1) + 1 := by omega
      have hpow_z : ‖z‖ ^ k = ‖z‖ ^ (k - 1) * ‖z‖ := by
        calc ‖z‖ ^ k = ‖z‖ ^ ((k - 1) + 1) := congrArg (‖z‖ ^ ·) hks
          _ = ‖z‖ ^ (k - 1) * ‖z‖ := pow_succ ‖z‖ (k - 1)
      have hpow_pos : 0 < ‖z‖ ^ (k - 1) := pow_pos hnorm_pos _
      have hcomb' : ((k : ℝ) * c_amp / 2) * ‖z‖ ^ (k - 1) ≤ (C_der * ‖z‖) * ‖z‖ ^ (k - 1) := by
        rw [hpow_z] at hcomb_raw
        linarith only [hcomb_raw]
      have hcancel : (k : ℝ) * c_amp / 2 ≤ C_der * ‖z‖ :=
        le_of_mul_le_mul_right hcomb' hpow_pos
      have hlt_r : ‖z‖ < (k * c_amp) / (4 * (C_der + 1)) := hnorm_lt.trans_le (min_le_right _ _)
      have hdenom_pos : 0 < 4 * (C_der + 1) := by linarith only [hC_der_nn]
      have hlt_mul : 4 * (C_der + 1) * ‖z‖ < (k : ℝ) * c_amp := by
        have h1 := (lt_div_iff₀ hdenom_pos).mp hlt_r
        linarith only [h1]
      have hlt_exp : 4 * C_der * ‖z‖ + 4 * ‖z‖ < (k : ℝ) * c_amp := by
        linarith only [hlt_mul, show 4 * (C_der + 1) * ‖z‖ = 4 * C_der * ‖z‖ + 4 * ‖z‖ by ring]
      have hkc_pos : 0 < (k : ℝ) * c_amp :=
        mul_pos (by exact_mod_cast (by omega : 0 < k)) hc_pos
      linarith only [hcancel, hlt_exp, hnorm_pos, hkc_pos]
    -- Banach contraction for multiplicity ≥ 2 near `0`
    have hVal_bd : ∀ z ∈ Metric.closedBall (0 : Plane) r₁,
        |y z - P z| ≤ C_val * ‖z‖ ^ (k + 1) ∧ |x z - Q z| ≤ C_val * ‖z‖ ^ (k + 1) := fun z hz =>
      ⟨(hCy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)),
       (hCx z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _))⟩
    have hDer_bd : ∀ z ∈ Metric.closedBall (0 : Plane) r₁, ∀ a : Fin 2,
        |WeylMap.partialP a y z - WeylMap.partialP a P z| ≤ C_der * ‖z‖ ^ k ∧
        |WeylMap.partialP a x z - WeylMap.partialP a Q z| ≤ C_der * ‖z‖ ^ k := by
      intro z hz a
      have hzk := pow_nonneg (norm_nonneg z) k
      fin_cases a
      · exact ⟨(hCy0 z hz).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hzk),
               (hCx0 z hz).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hzk)⟩
      · exact ⟨(hCy1 z hz).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hzk),
               (hCx1 z hz).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hzk)⟩
    obtain ⟨δ, hδ_pos, hmult⟩ := banach_mult_two_of_polar_jet hk_ge2 hc_pos hr₁_lt hr_iso_pos hr_iso_le
      hC_val_nn hC_der_nn hL_H_nn hy_bal hx_bal hCR hpolar hgradP_sq (hpa_hom y hy_at0) hL_H hVal_bd hDer_bd
    exact ⟨r_iso, hr_iso_pos, (Metric.ball_subset_ball (hr_iso_le.trans hr₁_lt.le)).trans hr₀_sub,
      hisol, δ, hδ_pos, hmult⟩

/-! ## 4. General Critical-Point Dichotomy (Arbitrary `z₀`, `q z₀`, `σ = ±1`) -/

/-- **Critical-point dichotomy for smooth `dx = σ *_q dy` (`σ = ±1`):**
At any critical point `z₀ ∈ U` (`fderiv ℝ y z₀ = 0`), either `(y, x)` is locally constant on an open
ball around `z₀`, or `z₀` is an isolated critical point of `y` and every `w ≠ (y z₀, x z₀)`
sufficiently close to `(y z₀, x z₀)` has at least two distinct preimages near `z₀`. -/
theorem critical_point_const_or_isolated_mult_two {U : Set Plane} (hU : IsOpen U) {z₀ : Plane}
    (hz₀ : z₀ ∈ U)
    {q : Plane → WeylMap.BaseMat}
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, WeylMap.IsPosDef2 (q z))
    {y x : Plane → ℝ}
    (hy_sm : ContDiffOn ℝ ∞ y U) (hx_sm : ContDiffOn ℝ ∞ x U)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hhodge : ∀ z ∈ U, ∀ a : Fin 2, WeylMap.partialP a x z = σ * WeylMap.hodgeStar q y z a)
    (hcrit : fderiv ℝ y z₀ = 0) :
    (∃ r > 0, Metric.ball z₀ r ⊆ U ∧
      ∀ z ∈ Metric.ball z₀ r, y z = y z₀ ∧ x z = x z₀) ∨
    (∃ r > 0, Metric.ball z₀ r ⊆ U ∧
      (∀ z ∈ Metric.ball z₀ r, z ≠ z₀ → fderiv ℝ y z ≠ 0) ∧
      ∃ δ > 0, ∀ w ∈ Metric.ball (y z₀, x z₀) δ, w ≠ (y z₀, x z₀) →
        ∃ z₁ ∈ Metric.ball z₀ r, ∃ z₂ ∈ Metric.ball z₀ r,
          z₁ ≠ z₂ ∧ (y z₁, x z₁) = w ∧ (y z₂, x z₂) = w) := by
  -- Upper-triangular Cholesky inverse `A` with `Aᵀ * q z₀ * A = 1` and `det A > 0`
  set Q₀ := q z₀
  have hQ₀ : WeylMap.IsPosDef2 Q₀ := hq_pos z₀ hz₀
  have hsq00_pos : 0 < Real.sqrt (Q₀ 0 0) := Real.sqrt_pos.mpr hQ₀.pos00
  have hsqD_pos : 0 < Real.sqrt Q₀.det := Real.sqrt_pos.mpr hQ₀.det_pos
  let a00 := (Real.sqrt (Q₀ 0 0))⁻¹
  let a01 := -Q₀ 0 1 / (Real.sqrt (Q₀ 0 0) * Real.sqrt Q₀.det)
  let a11 := Real.sqrt (Q₀ 0 0) / Real.sqrt Q₀.det
  let A : WeylMap.BaseMat := Matrix.of ![![a00, a01], ![0, a11]]
  have hAdet : 0 < A.det := by
    simp only [A, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero]
    exact mul_pos (inv_pos.mpr hsq00_pos) (div_pos hsq00_pos hsqD_pos)
  have hAQ₀A : Aᵀ * Q₀ * A = 1 := by
    have h00_sq : Real.sqrt (Q₀ 0 0) ^ 2 = Q₀ 0 0 := Real.sq_sqrt hQ₀.pos00.le
    have hD_sq : Real.sqrt Q₀.det ^ 2 = Q₀.det := Real.sq_sqrt hQ₀.det_pos.le
    have hdet_eq : Q₀.det = Q₀ 0 0 * Q₀ 1 1 - Q₀ 0 1 * Q₀ 0 1 := by
      rw [Matrix.det_fin_two, hQ₀.entry_symm]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte]
      change (a00 * Q₀ 0 0 + 0 * Q₀ 1 0) * a00 + (a00 * Q₀ 0 1 + 0 * Q₀ 1 1) * 0 = 1
      dsimp only [a00]; field_simp [hsq00_pos.ne']; rw [h00_sq]; ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply]
      change (a00 * Q₀ 0 0 + 0 * Q₀ 1 0) * a01 + (a00 * Q₀ 0 1 + 0 * Q₀ 1 1) * a11 = 0
      dsimp only [a00, a01, a11]; field_simp [hsq00_pos.ne', hsqD_pos.ne']; rw [h00_sq]; ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply]
      change (a01 * Q₀ 0 0 + a11 * Q₀ 1 0) * a00 + (a01 * Q₀ 0 1 + a11 * Q₀ 1 1) * 0 = 0
      rw [hQ₀.entry_symm]; dsimp only [a00, a01, a11]; field_simp [hsq00_pos.ne', hsqD_pos.ne']
      rw [h00_sq]; ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte]
      change (a01 * Q₀ 0 0 + a11 * Q₀ 1 0) * a01 + (a01 * Q₀ 0 1 + a11 * Q₀ 1 1) * a11 = 1
      rw [hQ₀.entry_symm]; dsimp only [a01, a11]; field_simp [hsq00_pos.ne', hsqD_pos.ne']
      rw [h00_sq, hD_sq, hdet_eq]; ring
  -- Invertible affine map `φ v := z₀ + A v` and its inverse `φ_inv z := A⁻¹ (z - z₀)`
  let A_lin : Plane →L[ℝ] Plane :=
    (a00 • ContinuousLinearMap.fst ℝ ℝ ℝ + a01 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (a11 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let A_inv_lin : Plane →L[ℝ] Plane :=
    (a00⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + (-a01 / (a00 * a11)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (a11⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ha00_pos : 0 < a00 := inv_pos.mpr hsq00_pos
  have ha11_pos : 0 < a11 := div_pos hsq00_pos hsqD_pos
  have hA_left : ∀ v, A_inv_lin (A_lin v) = v := fun v => by
    ext
    · simp only [A_lin, A_inv_lin, ContinuousLinearMap.prod_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]; field_simp [ha00_pos.ne', ha11_pos.ne']; ring
    · simp only [A_lin, A_inv_lin, ContinuousLinearMap.prod_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]; field_simp [ha11_pos.ne']
  have hA_right : ∀ v, A_lin (A_inv_lin v) = v := fun v => by
    ext
    · simp only [A_lin, A_inv_lin, ContinuousLinearMap.prod_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]; field_simp [ha00_pos.ne', ha11_pos.ne']; ring
    · simp only [A_lin, A_inv_lin, ContinuousLinearMap.prod_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]; field_simp [ha11_pos.ne']
  let φ : Plane → Plane := fun v => z₀ + A_lin v
  let φ_inv : Plane → Plane := fun z => A_inv_lin (z - z₀)
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_const.add A_lin.contDiff
  have hφ_inv_cont : Continuous φ_inv := A_inv_lin.continuous.comp (continuous_id.sub continuous_const)
  have hφ_jac : ∀ v, planeJac φ v = A := by
    intro v
    have hd : HasFDerivAt φ A_lin v := A_lin.hasFDerivAt.const_add z₀
    ext i j
    have h1 := fderiv_plane_eq_planeJac hd.differentiableAt j
    rw [hd.fderiv] at h1
    fin_cases i
    · fin_cases j
      · have h2 := congrArg Prod.fst h1
        simpa [planeBasis, A_lin, A] using h2.symm
      · have h2 := congrArg Prod.fst h1
        simpa [planeBasis, A_lin, A] using h2.symm
    · fin_cases j
      · have h2 := congrArg Prod.snd h1
        simpa [planeBasis, A_lin, A] using h2.symm
      · have h2 := congrArg Prod.snd h1
        simpa [planeBasis, A_lin, A] using h2.symm
  let U₁ : Set Plane := φ ⁻¹' U
  have hU₁ : IsOpen U₁ := hU.preimage hφ_sm.continuous
  have h0_U₁ : (0 : Plane) ∈ U₁ := by change z₀ + A_lin 0 ∈ U; simpa using hz₀
  let q₁ : Plane → WeylMap.BaseMat := fun v => Aᵀ * q (φ v) * A
  let y₁ : Plane → ℝ := fun v => y (φ v) - y z₀
  let x₁ : Plane → ℝ := fun v => σ * (x (φ v) - x z₀)
  have hq₁_sm : ∀ i j, ContDiffOn ℝ ∞ (fun v => q₁ v i j) U₁ := by
    have hqc : ∀ i j, ContDiffOn ℝ ∞ (fun v => q (φ v) i j) U₁ :=
      fun i j => (hq_sm i j).comp hφ_sm.contDiffOn (fun _ hv => hv)
    intro i j
    have heq : (fun v => q₁ v i j) = fun v =>
        (A 0 i * q (φ v) 0 0 + A 1 i * q (φ v) 1 0) * A 0 j +
        (A 0 i * q (φ v) 0 1 + A 1 i * q (φ v) 1 1) * A 1 j := by
      funext v; simp only [q₁, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [heq]
    exact (((contDiffOn_const.mul (hqc 0 0)).add (contDiffOn_const.mul (hqc 1 0))).mul contDiffOn_const).add
      (((contDiffOn_const.mul (hqc 0 1)).add (contDiffOn_const.mul (hqc 1 1))).mul contDiffOn_const)
  have hq₁_pos : ∀ v ∈ U₁, WeylMap.IsPosDef2 (q₁ v) := by
    intro v hv
    have hqv := hq_pos (φ v) hv
    refine ⟨?_, ?_, ?_⟩
    · simp only [q₁, Matrix.transpose_mul, Matrix.transpose_transpose, hqv.symm, Matrix.mul_assoc]
    · have hv_ne : A *ᵥ ![1, 0] ≠ 0 := by
        intro h0
        have := congrArg (A⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAdet.ne'),
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        have := congrFun this 0; norm_num at this
      have hpos := hqv.quad_pos hv_ne
      have heq : q₁ v 0 0 =
          ∑ i : Fin 2, ∑ j : Fin 2, q (φ v) i j * (A *ᵥ ![1, 0]) i * (A *ᵥ ![1, 0]) j := by
        simp [q₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rwa [heq]
    · simp only [q₁, Matrix.det_mul, Matrix.det_transpose]
      exact mul_pos (mul_pos hAdet hqv.det_pos) hAdet
  have hq₁0 : q₁ 0 = 1 := by
    have hφ0 : φ 0 = z₀ := by simp [φ]
    simpa [q₁, hφ0, Q₀] using hAQ₀A
  have hy₁_sm : ContDiffOn ℝ ∞ y₁ U₁ := (hy_sm.comp hφ_sm.contDiffOn (fun _ hv => hv)).sub contDiffOn_const
  have hx₁_sm : ContDiffOn ℝ ∞ x₁ U₁ :=
    contDiffOn_const.mul ((hx_sm.comp hφ_sm.contDiffOn (fun _ hv => hv)).sub contDiffOn_const)
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hhodge₁ : ∀ v ∈ U₁, ∀ a : Fin 2, WeylMap.partialP a x₁ v = WeylMap.hodgeStar q₁ y₁ v a := by
    intro v hv a
    have hdy_φ := (hy_sm.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
    have hdx_φ := (hx_sm.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
    have hdφ := hφ_sm.differentiable (by simp) v
    have hpb := hodgeStar_pullback_eq (σ₁ := 1) (hq_pos (φ v) hv) (by rw [hφ_jac v]) (by rw [hφ_jac v]; exact hAdet.ne')
      hdφ hdy_φ ((hdx_φ.const_mul σ))
      EventuallyEq.rfl EventuallyEq.rfl (fun c => by
        have hdc : fderiv ℝ (fun z => σ * x z) (φ v) (planeBasis c) =
            σ * fderiv ℝ x (φ v) (planeBasis c) := by
          rw [(hdx_φ.hasFDerivAt.const_mul σ).fderiv, _root_.smul_apply, smul_eq_mul]
        have hpa : WeylMap.partialP c (fun z => σ * x z) (φ v) = σ * WeylMap.partialP c x (φ v) := by
          fin_cases c <;> exact hdc
        rw [hpa, hhodge (φ v) hv c, ← mul_assoc, hσ_sq, one_mul]) a
    rw [hφ_jac v] at hpb
    simp only [hAdet, ↓reduceIte, one_mul] at hpb
    have hx₁_eq : WeylMap.partialP a x₁ v = WeylMap.partialP a ((fun z => σ * x z) ∘ φ) v := by
      have hconst : x₁ = fun u => ((fun z => σ * x z) ∘ φ) u - σ * x z₀ := by
        funext u; simp [x₁]; ring
      rw [hconst]
      have hd1 := ((hdx_φ.const_mul σ).comp v hdφ).hasFDerivAt.sub_const (σ * x z₀)
      have hfd : fderiv ℝ (fun u => ((fun z => σ * x z) ∘ φ) u - σ * x z₀) v =
          fderiv ℝ ((fun z => σ * x z) ∘ φ) v := hd1.fderiv
      fin_cases a <;> exact congrArg (fun L : Plane →L[ℝ] ℝ => L _) hfd
    have hy₁_eq : ∀ c : Fin 2, WeylMap.partialP c y₁ v = WeylMap.partialP c (y ∘ φ) v := by
      intro c
      have hd1 := (hdy_φ.comp v hdφ).hasFDerivAt.sub_const (y z₀)
      have hfd : fderiv ℝ y₁ v = fderiv ℝ (y ∘ φ) v := hd1.fderiv
      fin_cases c <;> exact congrArg (fun L : Plane →L[ℝ] ℝ => L _) hfd
    rw [hx₁_eq, hpb]
    unfold WeylMap.hodgeStar
    fin_cases a <;> simp only [q₁, hy₁_eq 0, hy₁_eq 1]
  have hy₁0 : y₁ 0 = 0 := by simp [y₁, φ]
  have hx₁0 : x₁ 0 = 0 := by simp [x₁, φ]
  have hcrit₁ : fderiv ℝ y₁ 0 = 0 := by
    have hφ0 : φ 0 = z₀ := by simp [φ]
    have hdy := (hy_sm.contDiffAt (hU.mem_nhds hz₀)).differentiableAt (by simp)
    have hdy0 : HasFDerivAt y (fderiv ℝ y (φ 0)) (φ 0) := by simpa [hφ0] using hdy.hasFDerivAt
    have hdφ := hφ_sm.differentiable (by simp) 0
    have h1 : HasFDerivAt y₁ ((fderiv ℝ y (φ 0)).comp (fderiv ℝ φ 0)) 0 :=
      (hdy0.comp (0 : Plane) hdφ.hasFDerivAt).sub_const (y z₀)
    rw [h1.fderiv, hφ0, hcrit, ContinuousLinearMap.zero_comp]
  -- Apply normalized theorem to `(q₁, y₁, x₁)` on `U₁`
  rcases normalized_critical_point_const_or_isolated_mult_two hU₁ h0_U₁ hq₁_sm hq₁_pos hq₁0
      hy₁_sm hx₁_sm hhodge₁ hy₁0 hx₁0 hcrit₁ with
      ⟨r, hr, hr_sub, hconst⟩ | ⟨r, hr, hr_sub, hisol, δ, hδ, hmult⟩
  · left
    have hopen : IsOpen (φ '' Metric.ball (0 : Plane) r) := by
      have heq : φ '' Metric.ball (0 : Plane) r = φ_inv ⁻¹' Metric.ball (0 : Plane) r := by
        ext z; constructor
        · rintro ⟨v, hv, rfl⟩; simpa [φ, φ_inv, hA_left] using hv
        · intro hz; exact ⟨φ_inv z, hz, by simp [φ, φ_inv, hA_right]⟩
      rw [heq]; exact Metric.isOpen_ball.preimage hφ_inv_cont
    obtain ⟨r', hr', hr'_sub⟩ := Metric.isOpen_iff.mp hopen z₀ ⟨0, Metric.mem_ball_self hr, by simp [φ]⟩
    refine ⟨r', hr', hr'_sub.trans (fun z ⟨v, hv, hzv⟩ => hzv ▸ hr_sub hv), fun z hz => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hr'_sub hz
    have h0 := hconst v hv
    refine ⟨sub_eq_zero.mp h0.1, ?_⟩
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0.2).resolve_left hσ_ne)
  · right
    have hopen : IsOpen (φ '' Metric.ball (0 : Plane) r) := by
      have heq : φ '' Metric.ball (0 : Plane) r = φ_inv ⁻¹' Metric.ball (0 : Plane) r := by
        ext z; constructor
        · rintro ⟨v, hv, rfl⟩; simpa [φ, φ_inv, hA_left] using hv
        · intro hz; exact ⟨φ_inv z, hz, by simp [φ, φ_inv, hA_right]⟩
      rw [heq]; exact Metric.isOpen_ball.preimage hφ_inv_cont
    obtain ⟨r', hr', hr'_sub⟩ := Metric.isOpen_iff.mp hopen z₀ ⟨0, Metric.mem_ball_self hr, by simp [φ]⟩
    -- Apply `normalized_critical_point_const_or_isolated_mult_two` on `U₁' := U₁ ∩ φ ⁻¹' Metric.ball z₀ r'`
    -- so that both multiplicity-2 preimages map directly into `Metric.ball z₀ r'`.
    let U₁' : Set Plane := U₁ ∩ φ ⁻¹' Metric.ball z₀ r'
    have hU₁' : IsOpen U₁' := hU₁.inter (Metric.isOpen_ball.preimage hφ_sm.continuous)
    have h0_U₁' : (0 : Plane) ∈ U₁' := ⟨h0_U₁, by change φ 0 ∈ Metric.ball z₀ r'; simp [φ, hr']⟩
    rcases normalized_critical_point_const_or_isolated_mult_two hU₁' h0_U₁'
        (fun i j => (hq₁_sm i j).mono inter_subset_left) (fun v hv => hq₁_pos v hv.1) hq₁0
        (hy₁_sm.mono inter_subset_left) (hx₁_sm.mono inter_subset_left)
        (fun v hv => hhodge₁ v hv.1) hy₁0 hx₁0 hcrit₁ with
        ⟨r₂, hr₂, hr₂_sub, hconst₂⟩ | ⟨r₂, hr₂, hr₂_sub, _, δ₂, hδ₂, hmult₂⟩
    · -- Contradicts `hisol` on `ball 0 (min r r₂)`!
      exfalso
      let rm := min r r₂ / 2
      have hrm_pos : 0 < rm := half_pos (lt_min hr hr₂)
      have hrm_lt : rm < min r r₂ := half_lt_self (lt_min hr hr₂)
      have hmem1 : (rm, (0 : ℝ)) ∈ Metric.ball (0 : Plane) r := by
        change dist (rm, (0 : ℝ)) 0 < r
        rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrm_pos,
          abs_zero, max_eq_left hrm_pos.le]
        exact hrm_lt.trans_le (min_le_left r r₂)
      have hmem2 : (rm, (0 : ℝ)) ∈ Metric.ball (0 : Plane) r₂ := by
        change dist (rm, (0 : ℝ)) 0 < r₂
        rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrm_pos,
          abs_zero, max_eq_left hrm_pos.le]
        exact hrm_lt.trans_le (min_le_right r r₂)
      have hne0 : (rm, (0 : ℝ)) ≠ 0 := fun h => hrm_pos.ne' (congrArg Prod.fst h)
      have hfd0 : fderiv ℝ y₁ (rm, (0 : ℝ)) = 0 := by
        have hev : y₁ =ᶠ[𝓝 (rm, (0 : ℝ))] fun _ => (0 : ℝ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hmem2] with v hv; exact (hconst₂ v hv).1
        rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      exact hisol _ hmem1 hne0 hfd0
    · refine ⟨r', hr', hr'_sub.trans (fun z ⟨v, hv, hzv⟩ => hzv ▸ hr_sub hv), ?_, δ₂, hδ₂, ?_⟩
      · intro z hz hzne hfy
        obtain ⟨v, hv, rfl⟩ := hr'_sub hz
        have hv0 : v ≠ 0 := fun h => hzne (by simp [h, φ])
        have hdy := (hy_sm.contDiffAt (hU.mem_nhds (hr_sub hv))).differentiableAt (by simp)
        have hdφ := hφ_sm.differentiable (by simp) v
        have h1 : HasFDerivAt y₁ ((fderiv ℝ y (φ v)).comp (fderiv ℝ φ v)) v :=
          (hdy.hasFDerivAt.comp v hdφ.hasFDerivAt).sub_const (y z₀)
        have hfy1 : fderiv ℝ y₁ v = 0 := by rw [h1.fderiv, hfy, ContinuousLinearMap.zero_comp]
        exact hisol v hv hv0 hfy1
      · intro w hw hwne
        let w₁ : Plane := (w.1 - y z₀, σ * (w.2 - x z₀))
        have hw₁_mem : w₁ ∈ Metric.ball (0 : Plane) δ₂ := by
          have hw_d : ‖w - (y z₀, x z₀)‖ < δ₂ := by simpa [dist_eq_norm] using hw
          have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
          have hnorm_eq : ‖w₁‖ = ‖w - (y z₀, x z₀)‖ := by
            simp [w₁, Prod.norm_def, Real.norm_eq_abs, hσ_abs]
          change dist w₁ 0 < δ₂
          rw [dist_zero_right, hnorm_eq]; exact hw_d
        have hw₁_ne : w₁ ≠ 0 := by
          intro h0; apply hwne; ext
          · exact sub_eq_zero.mp (congrArg Prod.fst h0)
          · have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
            exact sub_eq_zero.mp ((mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hσ_ne)
        obtain ⟨v₁, hv₁, v₂, hv₂, hvne, hFv₁, hFv₂⟩ := hmult₂ w₁ hw₁_mem hw₁_ne
        refine ⟨φ v₁, (hr₂_sub hv₁).2, φ v₂, (hr₂_sub hv₂).2, ?_, ?_, ?_⟩
        · intro heq; apply hvne
          have := congrArg φ_inv heq
          simpa [φ, φ_inv, hA_left] using this
        · ext
          · linarith [congrArg Prod.fst hFv₁]
          · have h2 : σ * (x (φ v₁) - x z₀) = σ * (w.2 - x z₀) := congrArg Prod.snd hFv₁
            have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
            linarith [mul_left_cancel₀ hσ_ne h2]
        · ext
          · linarith [congrArg Prod.fst hFv₂]
          · have h2 : σ * (x (φ v₂) - x z₀) = σ * (w.2 - x z₀) := congrArg Prod.snd hFv₂
            have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
            linarith [mul_left_cancel₀ hσ_ne h2]

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
