module

public import TruthMines.Results.IsingGap.DegreeTwoLocal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Existence of a nonnegative linear slow mode on any ferromagnetic Ising
background of maximum degree at most two, together with the elementary
high-temperature proof of Griffiths' first inequality (GKS-I). -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

private instance : Std.Commutative (fun a b : Finset V => a ∆ b) :=
  ⟨fun a b => symmDiff_comm a b⟩

private instance : Std.Associative (fun a b : Finset V => a ∆ b) :=
  ⟨fun a b c => symmDiff_assoc a b c⟩

/-- Uniform sum of a spin word over the hypercube: `2^|V|` if empty, `0` otherwise. -/
theorem sum_word (A : Finset V) :
    (∑ x : State V, word A x) = if A = ∅ then (2 : ℝ) ^ Fintype.card V else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp only [↓reduceIte, word_empty, Pi.one_apply, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [show Fintype.card (State V) = 2 ^ Fintype.card V by
      simp [State, Fintype.card_pi, Fintype.card_bool]]
    norm_cast
  · rw [ite_eq_right hA]
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hA
    have hinv : ∑ x : State V, word A (flipAt i x) = ∑ x : State V, word A x :=
      Fintype.sum_equiv (Equiv.ofBijective (flipAt i)
        ⟨fun x y h => by simpa using congrArg (flipAt i) h,
         fun x => ⟨flipAt i x, by simp⟩⟩) _ _ (fun _ => rfl)
    have hneg : ∑ x : State V, word A (flipAt i x) = -∑ x : State V, word A x := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro x _
      simp [word_flip, hi]
    linarith

/-- Product of two spin words is the word on their symmetric difference. -/
theorem word_mul_word (A B : Finset V) : word A * word B = word (A ∆ B) := by
  induction B using Finset.induction_on with
  | empty =>
    rw [word_empty, mul_one]
    have h : A ∆ ∅ = A := symmDiff_bot A
    rw [h]
  | insert i s hi ih =>
    have h1 : word (insert i s) = word s * spin i := by
      ext x; simp [word, prod_insert hi, mul_comm]
    have h2 : insert i s = s ∆ {i} := by
      ext k; simp only [mem_insert, mem_symmDiff, mem_singleton]
      by_cases hk : k = i <;> simp [hk, hi]
    rw [h1, ← mul_assoc, ih, ← word_toggle, h2, symmDiff_assoc]

/-- Product of a family of words is again a single spin word. -/
theorem exists_prod_word {ι : Type*} (S : Finset ι) (f : ι → Finset V) :
    ∃ B : Finset V, ∀ x : State V, (∏ e ∈ S, word (f e) x) = word B x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, fun x => by simp⟩
  | insert e s he ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨f e ∆ B, fun x => ?_⟩
    rw [prod_insert he, hB x]
    have h := congrFun (word_mul_word (f e) B) x
    simpa [Pi.mul_apply] using h

/-- Griffiths' first inequality (GKS-I) via the finite high-temperature expansion
on ordered pairs `(i, j) ∈ V × V`. -/
theorem gks1 {J : Bonds V} (hJ : Ferromagnetic J) (A : Finset V) :
    0 ≤ pairing J (word A) 1 := by
  let E : Finset (V × V) := univ
  have hgibbs (x : State V) :
      gibbs J x = (∏ e ∈ E, Real.cosh (J e.1 e.2 / 2)) *
        ∑ S ∈ E.powerset, (∏ e ∈ S, Real.tanh (J e.1 e.2 / 2)) *
          (∏ e ∈ S, word ({e.1} ∆ {e.2}) x) := by
    have hlog : logWeight J x = ∑ e ∈ E, (J e.1 e.2 / 2) * word ({e.1} ∆ {e.2}) x := by
      rw [logWeight, div_eq_mul_inv, sum_mul]
      rw [show (∑ e ∈ E, (J e.1 e.2 / 2) * word ({e.1} ∆ {e.2}) x) =
          ∑ i : V, ∑ j : V, (J i j / 2) * word ({i} ∆ {j}) x from
        Fintype.sum_prod_type _]
      apply sum_congr rfl
      intro i _
      rw [fieldAt, mul_sum, sum_mul]
      apply sum_congr rfl
      intro j _
      have hw : word ({i} ∆ {j}) x = spin i x * spin j x := by
        have h := congrFun (word_mul_word {i} {j}) x
        simpa [Pi.mul_apply] using h.symm
      rw [hw]; ring
    rw [gibbs, hlog, Real.exp_sum]
    have hexp (e : V × V) :
        Real.exp ((J e.1 e.2 / 2) * word ({e.1} ∆ {e.2}) x) =
        Real.cosh (J e.1 e.2 / 2) *
          (1 + Real.tanh (J e.1 e.2 / 2) * word ({e.1} ∆ {e.2}) x) := by
      rw [mul_comm, exp_spin _ _ (word_abs _ _), mul_comm (word _ x)]
    simp_rw [hexp]
    rw [prod_mul_distrib, prod_one_add]
    congr 1
    apply sum_congr rfl
    intro S _
    rw [prod_mul_distrib]
  simp only [pairing, Pi.one_apply, mul_one, hgibbs]
  have hC : 0 ≤ ∏ e ∈ E, Real.cosh (J e.1 e.2 / 2) :=
    prod_nonneg fun e _ => (Real.cosh_pos _).le
  let C := ∏ e ∈ E, Real.cosh (J e.1 e.2 / 2)
  let wt (S : Finset (V × V)) := ∏ e ∈ S, Real.tanh (J e.1 e.2 / 2)
  have hrew :
      (∑ x : State V, C * (∑ S ∈ E.powerset, wt S * (∏ e ∈ S, word ({e.1} ∆ {e.2}) x)) * word A x) =
      C * ∑ S ∈ E.powerset, wt S * ∑ x : State V, word A x * (∏ e ∈ S, word ({e.1} ∆ {e.2}) x) := by
    rw [mul_sum]
    trans ∑ S ∈ E.powerset, ∑ x : State V,
        C * (wt S * (∏ e ∈ S, word ({e.1} ∆ {e.2}) x)) * word A x
    · rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [mul_sum, sum_mul]
    · apply sum_congr rfl
      intro S _
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro x _; ring
  rw [hrew]
  apply mul_nonneg hC
  apply sum_nonneg
  intro S _
  apply mul_nonneg
  · exact prod_nonneg fun e _ => tanh_nonneg (div_nonneg (hJ.nonneg e.1 e.2) (by norm_num))
  · obtain ⟨B, hB⟩ := exists_prod_word S (fun e => {e.1} ∆ {e.2})
    have hsum : (∑ x : State V, word A x * ∏ e ∈ S, word ({e.1} ∆ {e.2}) x) =
        ∑ x : State V, word (A ∆ B) x := by
      apply sum_congr rfl
      intro x _
      rw [hB x]
      have hmul := congrFun (word_mul_word A B) x
      simpa [Pi.mul_apply] using hmul
    rw [hsum, sum_word]; split_ifs <;> positivity

theorem spin_pair_nonneg {J : Bonds V} (hJ : Ferromagnetic J) (a b : V) :
    0 ≤ pairing J (spin a) (spin b) := by
  have h := gks1 hJ ({a} ∆ {b})
  have hw : word ({a} ∆ {b}) = spin a * spin b := by
    rw [← word_mul_word]; simp
  rw [hw] at h
  simpa [pairing, Pi.mul_apply, mul_assoc] using h

/-- Linear observables `∑ k, c k • spin k` are uniquely determined by their coefficients. -/
theorem linear_eq_zero_iff (c : V → ℝ) :
    (∑ k, c k • spin k) = 0 ↔ c = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrFun (diff_linear i c) (fun _ => false)
    rw [h] at hi
    simpa [diff_apply] using hi.symm
  · rintro rfl; simp

/-- Dirichlet energy of a linear observable `∑ k, c k • spin k` depends only on `c k ^ 2`. -/
theorem linear_dirichlet {J : Bonds V} (hJ : Ferromagnetic J) (c : V → ℝ) :
    pairing J (∑ k, c k • spin k) (generator J (∑ k, c k • spin k)) =
      ∑ i, (c i) ^ 2 * pairing J (residual J i (spin i)) (residual J i (spin i)) := by
  rw [generator_pair hJ]
  apply sum_congr rfl
  intro i _
  have hres : residual J i (∑ k, c k • spin k) = c i • residual J i (spin i) := by
    ext x
    simp only [residual_apply, Pi.smul_apply, smul_eq_mul, diff_linear, diff_self, Pi.one_apply,
      mul_one]
    ring
  rw [hres, scale_pair, pair_scale]
  ring

private theorem pairing_sum_left {ι : Type*} (J : Bonds V) (s : Finset ι)
    (f : ι → Obs V) (g : Obs V) :
    pairing J (∑ k ∈ s, f k) g = ∑ k ∈ s, pairing J (f k) g := by
  rw [pairing_comm, pair_sum]
  exact sum_congr rfl fun k _ => pairing_comm J g (f k)

/-- Existence of a nonnegative linear slow mode on any `MaxDegTwo` ferromagnetic model. -/
theorem slow_linear_exists [Nonempty V] {J : Bonds V} (hJ : Ferromagnetic J) (hd : MaxDegTwo J) :
    ∃ c : V → ℝ, (∀ k, 0 ≤ c k) ∧ Slow J (∑ k, c k • spin k) := by
  -- Step 1: Extract the linear matrix of `generator J` on single spins.
  have hlin : ∀ i : V, ∃ a : V → ℝ, generator J (spin i) = ∑ j, a j • spin j := by
    intro i
    obtain ⟨w, _, _, hw⟩ := bias_linear_maxDegTwo hJ hd i
    refine ⟨fun j => (if j = i then 1 else 0) - w j, ?_⟩
    rw [generator_spin, hw]
    ext x
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_apply, apply_ite (fun g : Obs V => g x), Pi.zero_apply, sum_ite_eq', mem_univ,
      ↓reduceIte]
  -- Step 2: Obtain any slow mode `g` and project it orthogonally onto `span {spin k}` via the Gram matrix.
  obtain ⟨g, hg⟩ := slow_exists hJ
  let G : Matrix V V ℝ := Matrix.of fun i j => pairing J (spin i) (spin j)
  have hG_inj : Function.Injective G.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hzero : G.mulVec c = 0 := hc
    have hnorm : pairing J (∑ k, c k • spin k) (∑ k, c k • spin k) = 0 := by
      rw [pairing_sum_left]
      apply sum_eq_zero
      intro i _
      rw [scale_pair, pair_sum]
      have hi : (G.mulVec c) i = 0 := congrFun hzero i
      simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply] at hi
      have hsum : (∑ j, pairing J (spin i) (c j • spin j)) = 0 := by
        convert hi using 1
        apply sum_congr rfl
        intro j _; rw [pair_scale, mul_comm]
      rw [hsum, mul_zero]
    have hf0 : (∑ k, c k • spin k) = 0 := by
      by_contra hne
      exact (pairing_pos J hne).ne' hnorm
    exact (linear_eq_zero_iff c).mp hf0
  have hG_surj : Function.Surjective G.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hG_inj
  obtain ⟨c, hc⟩ := hG_surj (fun i => signal J g i)
  let g₁ : Obs V := ∑ k, c k • spin k
  have hproj (i : V) : pairing J g₁ (spin i) = signal J g i := by
    have hi := congrFun hc i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply] at hi
    rw [show pairing J g₁ (spin i) = ∑ k, c k * pairing J (spin k) (spin i) by
      rw [pairing_sum_left]
      exact sum_congr rfl fun k _ => scale_pair J _ _ _]
    rw [← hi]
    apply sum_congr rfl
    intro k _
    rw [pairing_comm, mul_comm]
  -- Step 3: `g₁` is nonzero because `g` has a strictly positive spin signal.
  have hg₁_ne : g₁ ≠ 0 := by
    intro hg₁0
    have hsig0 (i : V) : signal J g i = 0 := by
      rw [← hproj i, hg₁0]
      simp [pairing]
    have hex : ∃ i x, 0 < diff i g x := by
      by_contra hno
      push Not at hno
      have hd0 (i : V) (x : State V) : diff i g x = 0 :=
        le_antisymm (hno i x) (hg.increasing i x)
      have hgen0 : generator J g = 0 := by
        rw [generator]
        apply sum_eq_zero
        intro i _
        ext x; simp [residual_apply, hd0 i x]
      exact (dirichlet_pos hJ (hg.odd.centered J) hg.nonzero).ne' (by simp [hgen0, pairing])
    obtain ⟨i, x, hx⟩ := hex
    have hpos : 0 < pairing J 1 (variance J i * diff i g) := by
      rw [pairing]
      apply sum_pos'
      · intro y _
        have hv : 0 < variance J i y := by
          simp only [variance, Pi.sub_apply, Pi.one_apply, Pi.mul_apply]
          have hb := abs_lt.mp (bias_abs J i y)
          nlinarith
        exact mul_nonneg (mul_nonneg (gibbs_pos J y).le (by simp))
          (mul_nonneg hv.le (hg.increasing i y))
      · refine ⟨x, mem_univ x, ?_⟩
        have hv : 0 < variance J i x := by
          simp only [variance, Pi.sub_apply, Pi.one_apply, Pi.mul_apply]
          have hb := abs_lt.mp (bias_abs J i x)
          nlinarith
        simp only [Pi.one_apply, mul_one, Pi.mul_apply]
        exact mul_pos (gibbs_pos J x) (mul_pos hv hx)
    have hid := hg.signal_identity hJ i
    rw [hsig0 i, mul_zero] at hid
    linarith
  -- Step 4: `generator J g₁ = gap J • g₁` because `generator J` preserves `span {spin k}`.
  have hg₁_eigen : generator J g₁ = gap J • g₁ := by
    choose a ha using hlin
    let d : V → ℝ := fun j => (∑ i, c i * a i j) - gap J * c j
    have hdiff : generator J g₁ - gap J • g₁ = ∑ j, d j • spin j := by
      have hgen : generator J g₁ = ∑ j, (∑ i, c i * a i j) • spin j := by
        have h1 : generator J g₁ = ∑ i, c i • generator J (spin i) := by
          unfold g₁
          have hsum : ∀ (s : Finset V), generator J (∑ i ∈ s, c i • spin i) =
              ∑ i ∈ s, c i • generator J (spin i) := by
            intro s
            induction s using Finset.induction_on with
            | empty => ext x; simp [generator, residual_apply, diff_apply]
            | insert i s hi ih =>
              rw [sum_insert hi, generator_add, generator_scale, ih, sum_insert hi]
          exact hsum univ
        rw [h1]
        ext x
        simp only [ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro i _; ring
      rw [hgen]
      ext x
      simp only [d, g₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
    have horth (m : V) : pairing J (generator J g₁ - gap J • g₁) (spin m) = 0 := by
      rw [sub_pair, scale_pair, pairing_comm J (generator J g₁), self_adjoint hJ (spin m) g₁,
        ha m, pair_sum]
      have h1 : (∑ j, pairing J g₁ (a m j • spin j)) = ∑ j, a m j * signal J g j := by
        apply sum_congr rfl
        intro j _
        rw [pair_scale, hproj j]
      have h2 : pairing J g (generator J (spin m)) = ∑ j, a m j * signal J g j := by
        rw [ha m, pair_sum]
        apply sum_congr rfl
        intro j _
        rw [pair_scale]; rfl
      rw [h1, ← h2, self_adjoint hJ g (spin m), hg.eigen, pair_scale, pairing_comm, hproj m]
      unfold signal; ring
    have hnorm0 : pairing J (generator J g₁ - gap J • g₁) (generator J g₁ - gap J • g₁) = 0 := by
      rw [hdiff, pair_sum]
      apply sum_eq_zero
      intro j _
      rw [pair_scale, ← hdiff, horth j, mul_zero]
    have h0 : generator J g₁ - gap J • g₁ = 0 := by
      by_contra hne
      exact (pairing_pos J hne).ne' hnorm0
    exact sub_eq_zero.mp h0
  -- Step 5: Replace `c k` by `|c k|`: energy is preserved and norm weakly increases by GKS-I.
  let c' : V → ℝ := fun k => |c k|
  let f : Obs V := ∑ k, c' k • spin k
  have hc'_nonneg (k : V) : 0 ≤ c' k := abs_nonneg _
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hc'0 : c' = 0 := (linear_eq_zero_iff c').mp hf0
    have hc0 : c = 0 := by
      ext k
      have hk : |c k| = 0 := congrFun hc'0 k
      exact abs_eq_zero.mp hk
    exact hg₁_ne ((linear_eq_zero_iff c).mpr hc0)
  have hf_odd : Antisymmetric f := by
    intro x
    simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spin_rev, mul_neg,
      sum_neg_distrib]
  have hf_inc : Increasing f := by
    intro i x
    rw [show diff i f x = c' i from congrFun (diff_linear i c') x]
    exact hc'_nonneg i
  have hf_energy : pairing J f (generator J f) = pairing J g₁ (generator J g₁) := by
    rw [linear_dirichlet hJ c', linear_dirichlet hJ c]
    apply sum_congr rfl
    intro i _
    simp [c']
  have hf_norm : pairing J g₁ g₁ ≤ pairing J f f := by
    have hexpand (a : V → ℝ) :
        pairing J (∑ k, a k • spin k) (∑ k, a k • spin k) =
          ∑ i, ∑ j, a i * a j * pairing J (spin i) (spin j) := by
      rw [pairing_sum_left]
      apply sum_congr rfl
      intro i _
      rw [scale_pair, pair_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [pair_scale]; ring
    rw [hexpand c, hexpand c']
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (spin_pair_nonneg hJ i j)
    calc c i * c j ≤ |c i * c j| := le_abs_self _
      _ = |c i| * |c j| := abs_mul _ _
  have hgap_nonneg : 0 ≤ gap J := by
    have h1 := hg.energy
    have h2 := (dirichlet_pos hJ (hg.odd.centered J) hg.nonzero).le
    have h3 := pairing_pos J hg.nonzero
    nlinarith
  have hle : pairing J f (generator J f) ≤ gap J * pairing J f f := by
    rw [hf_energy, hg₁_eigen, pair_scale]
    exact mul_le_mul_of_nonneg_left hf_norm hgap_nonneg
  have hge : gap J * pairing J f f ≤ pairing J f (generator J f) :=
    (poincare J).2 f (hf_odd.centered J)
  have heigen : generator J f = gap J • f :=
    gap_eigenvector hJ (hf_odd.centered J) (le_antisymm hle hge)
  exact ⟨c', hc'_nonneg, ⟨hf_ne, hf_odd, hf_inc, heigen⟩⟩

end TruthMines.Results.IsingGap
