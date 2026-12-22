module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import TruthMines.BlackHoleUniqueness.WeylErnstRicci

/-!
# Stage 2: Weyl–Ernst PDE Verification, Eddington–Finkelstein Pullback, and Analytic Continuation

Proves `satisfiesEinsteinVacuum4_distortedExtremalKerr` for every `a₀ > 0`, `N : ℕ`, and arbitrary
multipole sequence `q : ℕ → ℝ`:
1. Lifts `(U, Φ, Σ, V, X, C, S, Â, B̂, C̃, Ĵ)` to smooth fields on `Vec4` and discharges all 5
   Weyl–Papapetrou scalar PDEs (`wpErnstW`, `wpQuad12`, `wpQuadDiff`, `wpQuadSum`, `wpErnstF`) on
   `weylRegDomain4 a₀ N q = {z | z 1 ≠ 0 ∧ |z 2| < 1 ∧ Â(z 1, z 2) ≠ 0}` via
   `WeylErnstPotentials.lean` and `ernst_im_Z_eq_zero`.
2. Pulls back `ricci4 = 0` along the two-sided Eddington–Finkelstein map `efToWeyl4 a₀` via
   `ricci4_pullback_on` to obtain `ricci4 (distortedExtremalKerrMetric4 a₀ N q) = 0` on
   `weylRegDomain4 a₀ N q`.
3. Extends `ricci4 = 0` across `{r = 0} ∪ {Â = 0}` to all of `distortedExtremalKerrDomain4 a₀ N q`
   by continuity of `ricci4` and 1D real-analytic isolated zeros of `r ↦ Â(r, y)` anchored at
   `Â(0, y) = -a₀²(1 - y²) ≠ 0`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Congruence of `ricci4` on open sets and `liftRY4` derivative bridge -/

lemma ricci4_congr_open {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ y ∈ U, g₁ y = g₂ y) {x : Vec4} (hx : x ∈ U)
    (μ ν : Fin 4) :
    ricci4 g₁ x μ ν = ricci4 g₂ x μ ν := by
  have hchris : ∀ y ∈ U, ∀ σ a b : Fin 4, christoffel4 g₁ y σ a b = christoffel4 g₂ y σ a b := by
    intro y hy σ a b
    have hev_entry : ∀ p q : Fin 4,
        (fun w => g₁ w p q) =ᶠ[𝓝 y] (fun w => g₂ w p q) := by
      intro p q
      filter_upwards [hU.mem_nhds hy] with w hw
      rw [heq w hw]
    unfold christoffel4
    rw [heq y hy]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_eq_of_eventuallyEq (hev_entry a ρ) b,
      pderiv4_eq_of_eventuallyEq (hev_entry b ρ) a,
      pderiv4_eq_of_eventuallyEq (hev_entry a b) ρ]
  have hev_c : ∀ σ a b : Fin 4,
      (fun w => christoffel4 g₁ w σ a b) =ᶠ[𝓝 x] (fun w => christoffel4 g₂ w σ a b) := by
    intro σ a b
    filter_upwards [hU.mem_nhds hx] with w hw
    exact hchris w hw σ a b
  unfold ricci4 riemann4
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pderiv4_eq_of_eventuallyEq (hev_c σ ν μ) σ,
    pderiv4_eq_of_eventuallyEq (hev_c σ σ μ) ν]
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [hchris x hx σ σ lam, hchris x hx lam ν μ, hchris x hx σ ν lam, hchris x hx lam σ μ]

lemma pderiv4_one_liftRY4 {F : ℝ → ℝ → ℝ} {z : Vec4}
    (hd : DifferentiableAt ℝ (liftRY4 F) z) :
    pderiv4 1 (liftRY4 F) z = deriv (fun s => F s (z 2)) (z 1) := by
  have hline := hasDerivAt_line_pderiv4 hd 1
  have hfn : (fun t : ℝ => liftRY4 F (z + t • basisVec4 1)) =
      fun t : ℝ => F (z 1 + t) (z 2) := by
    ext t
    dsimp only [liftRY4]
    rw [shift_basisVec4_apply, shift_basisVec4_apply]
    simp
  rw [hfn] at hline
  have hsub : HasDerivAt (fun s : ℝ => s - z 1) 1 (z 1) := by
    simpa using (hasDerivAt_id (z 1)).sub_const (z 1)
  have h0 : z 1 - z 1 = 0 := sub_self (z 1)
  have hline' : HasDerivAt (fun t : ℝ => F (z 1 + t) (z 2))
      (pderiv4 1 (liftRY4 F) z) (z 1 - z 1) := by rwa [h0]
  have hcomp : HasDerivAt ((fun t : ℝ => F (z 1 + t) (z 2)) ∘ fun s : ℝ => s - z 1)
      (pderiv4 1 (liftRY4 F) z * 1) (z 1) :=
    HasDerivAt.comp (z 1) hline' hsub
  have hfun : ((fun t : ℝ => F (z 1 + t) (z 2)) ∘ fun s : ℝ => s - z 1) =
      fun s : ℝ => F s (z 2) := by ext s; dsimp [Function.comp]; ring_nf
  rw [hfun, mul_one] at hcomp
  exact hcomp.deriv.symm

lemma pderiv4_two_liftRY4 {F : ℝ → ℝ → ℝ} {z : Vec4}
    (hd : DifferentiableAt ℝ (liftRY4 F) z) :
    pderiv4 2 (liftRY4 F) z = deriv (fun t => F (z 1) t) (z 2) := by
  have hline := hasDerivAt_line_pderiv4 hd 2
  have hfn : (fun t : ℝ => liftRY4 F (z + t • basisVec4 2)) =
      fun t : ℝ => F (z 1) (z 2 + t) := by
    ext t
    dsimp only [liftRY4]
    rw [shift_basisVec4_apply, shift_basisVec4_apply]
    simp
  rw [hfn] at hline
  have hsub : HasDerivAt (fun s : ℝ => s - z 2) 1 (z 2) := by
    simpa using (hasDerivAt_id (z 2)).sub_const (z 2)
  have h0 : z 2 - z 2 = 0 := sub_self (z 2)
  have hline' : HasDerivAt (fun t : ℝ => F (z 1) (z 2 + t))
      (pderiv4 2 (liftRY4 F) z) (z 2 - z 2) := by rwa [h0]
  have hcomp : HasDerivAt ((fun t : ℝ => F (z 1) (z 2 + t)) ∘ fun s : ℝ => s - z 2)
      (pderiv4 2 (liftRY4 F) z * 1) (z 2) :=
    HasDerivAt.comp (z 2) hline' hsub
  have hfun : ((fun t : ℝ => F (z 1) (z 2 + t)) ∘ fun s : ℝ => s - z 2) =
      fun s : ℝ => F (z 1) s := by ext s; dsimp [Function.comp]; ring_nf
  rw [hfun, mul_one] at hcomp
  exact hcomp.deriv.symm

/-! ### 2. Smooth `Vec4` lifts of Weyl–Ernst potentials and their PDEs -/

def weylU4 (N : ℕ) (q : ℕ → ℝ) : Vec4 → ℝ := liftRY4 (weylPotentialU N q)
def weylPhi4 (N : ℕ) (q : ℕ → ℝ) : Vec4 → ℝ := liftRY4 (weylPotentialPhi N q)
def weylSig4 (N : ℕ) (q : ℕ → ℝ) : Vec4 → ℝ := liftRY4 (weylPotentialSigma N q)
def weylV4 (N : ℕ) (q : ℕ → ℝ) : Vec4 → ℝ := liftRY4 (weylPotentialV N q)

lemma contDiff_legendreP_coord2 (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => legendreP m (z 2)) :=
  (contDiff_legendreP m).comp (contDiff_coord4 2)

lemma contDiff_weylU4 (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylU4 N q) := by
  have hfn : weylU4 N q = fun z : Vec4 =>
      ∑ n ∈ Finset.Icc 2 N, q n * (z 1) ^ n * legendreP n (z 2) := rfl
  rw [hfn]
  exact ContDiff.sum fun n _ =>
    (contDiff_const.mul ((contDiff_coord4 1).pow n)).mul (contDiff_legendreP_coord2 n)

lemma contDiff_weylPhi4 (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylPhi4 N q) := by
  have hfn : weylPhi4 N q = fun z : Vec4 =>
      ∑ n ∈ Finset.Icc 2 N, q n * (z 1) ^ n * legendreP (n - 1) (z 2) := rfl
  rw [hfn]
  exact ContDiff.sum fun n _ =>
    (contDiff_const.mul ((contDiff_coord4 1).pow n)).mul (contDiff_legendreP_coord2 (n - 1))

lemma contDiff_weylSig4 (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylSig4 N q) := by
  have hfn : weylSig4 N q = fun z : Vec4 =>
      ∑ n ∈ Finset.Icc 2 N,
        q n * (z 1) ^ n * (z 2 * legendreP (n - 1) (z 2) - legendreP (n - 2) (z 2)) := rfl
  rw [hfn]
  exact ContDiff.sum fun n _ =>
    (contDiff_const.mul ((contDiff_coord4 1).pow n)).mul
      (((contDiff_coord4 2).mul (contDiff_legendreP_coord2 (n - 1))).sub
        (contDiff_legendreP_coord2 (n - 2)))

lemma contDiff_weylV4 (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylV4 N q) := by
  have hfn : weylV4 N q = fun z : Vec4 =>
      ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
        ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * (z 1) ^ (n + k) *
          (legendreP n (z 2) * legendreP k (z 2) -
           legendreP (n - 1) (z 2) * legendreP (k - 1) (z 2)) := rfl
  rw [hfn]
  exact ContDiff.sum fun n _ => ContDiff.sum fun k _ =>
    (contDiff_const.mul ((contDiff_coord4 1).pow (n + k))).mul
      (((contDiff_legendreP_coord2 n).mul (contDiff_legendreP_coord2 k)).sub
        ((contDiff_legendreP_coord2 (n - 1)).mul (contDiff_legendreP_coord2 (k - 1))))

lemma contDiff_pderiv4_global (μ : Fin 4) {g : Vec4 → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (pderiv4 μ g) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_pderiv4_top μ isOpen_univ hg.contDiffOn

lemma weylU4_pderivs (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    pderiv4 1 (weylU4 N q) z = deriv (fun s => weylPotentialU N q s (z 2)) (z 1) ∧
    pderiv4 2 (weylU4 N q) z = deriv (fun t => weylPotentialU N q (z 1) t) (z 2) ∧
    pderiv4 1 (pderiv4 1 (weylU4 N q)) z =
      deriv (fun s => deriv (fun s' => weylPotentialU N q s' (z 2)) s) (z 1) ∧
    pderiv4 2 (pderiv4 2 (weylU4 N q)) z =
      deriv (fun t => deriv (fun t' => weylPotentialU N q (z 1) t') t) (z 2) ∧
    pderiv4 2 (pderiv4 1 (weylU4 N q)) z = pderiv4 1 (pderiv4 2 (weylU4 N q)) z := by
  have hdU := contDiff_weylU4 N q
  have h1 : ∀ w : Vec4, pderiv4 1 (weylU4 N q) w =
      liftRY4 (fun r y => deriv (fun s => weylPotentialU N q s y) r) w := fun w =>
    pderiv4_one_liftRY4 (hdU.differentiable (by simp) w)
  have h2 : ∀ w : Vec4, pderiv4 2 (weylU4 N q) w =
      liftRY4 (fun r y => deriv (fun t => weylPotentialU N q r t) y) w := fun w =>
    pderiv4_two_liftRY4 (hdU.differentiable (by simp) w)
  have hfn1 : pderiv4 1 (weylU4 N q) =
      liftRY4 (fun r y => deriv (fun s => weylPotentialU N q s y) r) := funext h1
  have hfn2 : pderiv4 2 (weylU4 N q) =
      liftRY4 (fun r y => deriv (fun t => weylPotentialU N q r t) y) := funext h2
  have hd1 : DifferentiableAt ℝ (liftRY4 (fun r y => deriv (fun s => weylPotentialU N q s y) r)) z := by
    rw [← hfn1]; exact (contDiff_pderiv4_global 1 hdU).differentiable (by simp) z
  have hd2 : DifferentiableAt ℝ (liftRY4 (fun r y => deriv (fun t => weylPotentialU N q r t) y)) z := by
    rw [← hfn2]; exact (contDiff_pderiv4_global 2 hdU).differentiable (by simp) z
  refine ⟨h1 z, h2 z, ?_, ?_, ?_⟩
  · conv_lhs => rw [hfn1]
    exact pderiv4_one_liftRY4 hd1
  · conv_lhs => rw [hfn2]
    exact pderiv4_two_liftRY4 hd2
  · exact pderiv4_comm 2 1 (hdU.contDiffAt.of_le (by simp))

lemma weylPotentials4_pdes (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    let r := z 1
    let y := z 2
    let Ur := pderiv4 1 (weylU4 N q) z
    let Uy := pderiv4 2 (weylU4 N q) z
    let Urr := pderiv4 1 (pderiv4 1 (weylU4 N q)) z
    let Uyy := pderiv4 2 (pderiv4 2 (weylU4 N q)) z
    (r * pderiv4 1 (weylPhi4 N q) z = y * r * Ur + (1 - y ^ 2) * Uy) ∧
    (pderiv4 2 (weylPhi4 N q) z = -(r * Ur) + y * Uy) ∧
    (pderiv4 2 (weylSig4 N q) z = r * pderiv4 1 (weylPhi4 N q) z) ∧
    (r * pderiv4 1 (weylSig4 N q) z = weylSig4 N q z - (1 - y ^ 2) * pderiv4 2 (weylPhi4 N q) z) ∧
    (r * pderiv4 1 (weylV4 N q) z = (r * Ur) ^ 2 - (r * pderiv4 1 (weylPhi4 N q) z) ^ 2) ∧
    (pderiv4 2 (weylV4 N q) z =
      y * (r * Ur) ^ 2 + 2 * (1 - y ^ 2) * (r * Ur) * Uy - y * (1 - y ^ 2) * Uy ^ 2) ∧
    ((1 - y ^ 2) * Uyy = -(r ^ 2 * Urr + 2 * r * Ur) + 2 * y * Uy) := by
  rcases weylU4_pderivs N q z with ⟨hUr, hUy, hUrr, hUyy, _⟩
  have hPhir : pderiv4 1 (weylPhi4 N q) z =
      deriv (fun s => weylPotentialPhi N q s (z 2)) (z 1) :=
    pderiv4_one_liftRY4 ((contDiff_weylPhi4 N q).differentiable (by simp) z)
  have hPhiy : pderiv4 2 (weylPhi4 N q) z =
      deriv (fun t => weylPotentialPhi N q (z 1) t) (z 2) :=
    pderiv4_two_liftRY4 ((contDiff_weylPhi4 N q).differentiable (by simp) z)
  have hSigr : pderiv4 1 (weylSig4 N q) z =
      deriv (fun s => weylPotentialSigma N q s (z 2)) (z 1) :=
    pderiv4_one_liftRY4 ((contDiff_weylSig4 N q).differentiable (by simp) z)
  have hSigy : pderiv4 2 (weylSig4 N q) z =
      deriv (fun t => weylPotentialSigma N q (z 1) t) (z 2) :=
    pderiv4_two_liftRY4 ((contDiff_weylSig4 N q).differentiable (by simp) z)
  have hVr : pderiv4 1 (weylV4 N q) z =
      deriv (fun s => weylPotentialV N q s (z 2)) (z 1) :=
    pderiv4_one_liftRY4 ((contDiff_weylV4 N q).differentiable (by simp) z)
  have hVy : pderiv4 2 (weylV4 N q) z =
      deriv (fun t => weylPotentialV N q (z 1) t) (z 2) :=
    pderiv4_two_liftRY4 ((contDiff_weylV4 N q).differentiable (by simp) z)
  dsimp only
  rw [hUr, hUy, hUrr, hUyy, hPhir, hPhiy, hSigr, hSigy, hVr, hVy]
  refine ⟨?_, weylPotential_pde_phi_y N q (z 1) (z 2),
    weylPotential_pde_sigma_y N q (z 1) (z 2), ?_,
    weylPotential_pde_V_r N q (z 1) (z 2), ?_,
    weylPotential_pde_U_laplace N q (z 1) (z 2)⟩
  · have h := weylPotential_pde_phi_r N q (z 1) (z 2); linarith
  · have h := weylPotential_pde_sigma_r N q (z 1) (z 2)
    change z 1 * deriv (fun s => weylPotentialSigma N q s (z 2)) (z 1) =
      weylPotentialSigma N q (z 1) (z 2) -
        (1 - (z 2) ^ 2) * deriv (fun t => weylPotentialPhi N q (z 1) t) (z 2)
    linarith
  · have h := weylPotential_pde_V_y N q (z 1) (z 2); linarith

/-! ### 3. Lifted Weyl–Ernst algebraic fields on `Vec4` and their exact derivatives -/

def weylX4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylErnstX a₀ N q (z 1) (z 2)

def weylC4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylErnstC a₀ N q (z 1) (z 2)

def weylS4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylErnstS a₀ N q (z 1) (z 2)

def weylA4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylErnstA a₀ N q (z 1) (z 2)

def weylAp4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  (weylX4 a₀ N q z) ^ 2 + (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2

def weylB4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  distortedExtremalKerrB a₀ N q (z 1) (z 2)

def weylCt4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylErnstCt a₀ N q (z 1) (z 2)

def weylJ4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylErnstJ a₀ N q (z 1) (z 2)

def weylEU2_4 (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  Real.exp (2 * weylU4 N q z)

def weylEV2_4 (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  Real.exp (2 * weylV4 N q z)

def weylF4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylEU2_4 N q z * weylA4 a₀ N q z / weylB4 a₀ N q z

def weylW4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  2 * z 1 * weylCt4 a₀ N q z / (weylEU2_4 N q z * weylA4 a₀ N q z)

def weylM4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylA4 a₀ N q z * weylEV2_4 N q z

def weylPsi4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylEU2_4 N q z * weylJ4 a₀ N q z / weylB4 a₀ N q z

def weylB1_4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  weylX4 a₀ N q z + a₀

def weylB2_4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  -(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z)

def weylB2re4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  (weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2

def weylB2im4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z

def weylWr0_4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  2 * (z 1 * pderiv4 1 (weylU4 N q) z * weylAp4 a₀ N q z + a₀ * weylX4 a₀ N q z)

def weylWr1_4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  2 * weylX4 a₀ N q z *
    (2 * weylC4 a₀ N q z * (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z - weylS4 a₀ N q z)

def weylWy0_4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  2 * (pderiv4 2 (weylU4 N q) z * weylAp4 a₀ N q z - weylC4 a₀ N q z * weylS4 a₀ N q z)

def weylWy1_4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  (-2 * weylC4 a₀ N q z) * (2 * z 1 * pderiv4 1 (weylU4 N q) z * weylX4 a₀ N q z + a₀)

/-- Open off-horizon, off-ergosurface Weyl–Papapetrou regular domain
`V_reg = {z ∈ ℝ⁴ | z 1 ≠ 0 ∧ |z 2| < 1 ∧ Â(z 1, z 2) ≠ 0}`. -/
def weylRegDomain4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) : Set Vec4 :=
  {z : Vec4 | z 1 ≠ 0 ∧ |z 2| < 1 ∧ weylA4 a₀ N q z ≠ 0}

lemma contDiff_weylX4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylX4 a₀ N q) := by
  have hfn : weylX4 a₀ N q = fun z => z 1 + 2 * a₀ * weylSig4 N q z := rfl
  rw [hfn]
  exact (contDiff_coord4 1).add (contDiff_const.mul (contDiff_weylSig4 N q))

lemma contDiff_weylC4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylC4 a₀ N q) := by
  have hfn : weylC4 a₀ N q = fun z =>
      (1 / 2 : ℝ) * a₀ * (Real.exp (2 * weylPhi4 N q z) + Real.exp (-2 * weylPhi4 N q z)) := rfl
  rw [hfn]
  exact contDiff_const.mul
    (((contDiff_const.mul (contDiff_weylPhi4 N q)).exp).add
      ((contDiff_const.mul (contDiff_weylPhi4 N q)).exp))

lemma contDiff_weylS4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylS4 a₀ N q) := by
  have hfn : weylS4 a₀ N q = fun z =>
      (1 / 2 : ℝ) * a₀ * (Real.exp (2 * weylPhi4 N q z) - Real.exp (-2 * weylPhi4 N q z)) := rfl
  rw [hfn]
  exact contDiff_const.mul
    (((contDiff_const.mul (contDiff_weylPhi4 N q)).exp).sub
      ((contDiff_const.mul (contDiff_weylPhi4 N q)).exp))

lemma contDiff_weylA4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylA4 a₀ N q) := by
  have hfn : weylA4 a₀ N q = fun z =>
      (weylX4 a₀ N q z) ^ 2 - (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2 := rfl
  rw [hfn]
  exact ((contDiff_weylX4 a₀ N q).pow 2).sub
    ((contDiff_const.sub ((contDiff_coord4 2).pow 2)).mul ((contDiff_weylC4 a₀ N q).pow 2))

lemma contDiff_weylAp4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylAp4 a₀ N q) :=
  ((contDiff_weylX4 a₀ N q).pow 2).add
    ((contDiff_const.sub ((contDiff_coord4 2).pow 2)).mul ((contDiff_weylC4 a₀ N q).pow 2))

lemma contDiff_weylB4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylB4 a₀ N q) := by
  have hfn : weylB4 a₀ N q = fun z =>
      (weylX4 a₀ N q z + a₀) ^ 2 + (z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) ^ 2 := by
    ext z; exact distortedExtremalKerrB_eq_Bh a₀ N q (z 1) (z 2)
  rw [hfn]
  exact (((contDiff_weylX4 a₀ N q).add contDiff_const).pow 2).add
    ((((contDiff_coord4 2).mul (contDiff_weylC4 a₀ N q)).add (contDiff_weylS4 a₀ N q)).pow 2)

lemma contDiff_weylCt4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylCt4 a₀ N q) := by
  have hfn : weylCt4 a₀ N q = fun z =>
      a₀ * (1 - (z 2) ^ 2) * weylC4 a₀ N q z +
        weylX4 a₀ N q z * (weylC4 a₀ N q z + z 2 * weylS4 a₀ N q z) := rfl
  rw [hfn]
  exact ((contDiff_const.mul (contDiff_const.sub ((contDiff_coord4 2).pow 2))).mul
      (contDiff_weylC4 a₀ N q)).add
    ((contDiff_weylX4 a₀ N q).mul
      ((contDiff_weylC4 a₀ N q).add ((contDiff_coord4 2).mul (contDiff_weylS4 a₀ N q))))

lemma contDiff_weylJ4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylJ4 a₀ N q) := by
  have hfn : weylJ4 a₀ N q = fun z =>
      2 * weylX4 a₀ N q z * weylS4 a₀ N q z -
        2 * a₀ * z 2 * weylC4 a₀ N q z := rfl
  rw [hfn]
  exact ((contDiff_const.mul (contDiff_weylX4 a₀ N q)).mul (contDiff_weylS4 a₀ N q)).sub
    ((contDiff_const.mul (contDiff_coord4 2)).mul (contDiff_weylC4 a₀ N q))

lemma contDiff_weylEU2_4 (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylEU2_4 N q) :=
  (contDiff_const.mul (contDiff_weylU4 N q)).exp

lemma contDiff_weylEV2_4 (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylEV2_4 N q) :=
  (contDiff_const.mul (contDiff_weylV4 N q)).exp

lemma isOpen_weylRegDomain4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    IsOpen (weylRegDomain4 a₀ N q) := by
  have h1 : IsOpen {z : Vec4 | z 1 ≠ 0} := isOpen_ne.preimage (contDiff_coord4 (n := ⊤) 1).continuous
  have h2 : IsOpen {z : Vec4 | |z 2| < 1} :=
    isOpen_lt ((contDiff_coord4 (n := ⊤) 2).continuous.abs) continuous_const
  have h3 : IsOpen {z : Vec4 | weylA4 a₀ N q z ≠ 0} :=
    isOpen_ne.preimage (contDiff_weylA4 a₀ N q).continuous
  exact h1.inter (h2.inter h3)

lemma weylB4_pos_of_mem_reg {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {z : Vec4}
    (hz : z ∈ weylRegDomain4 a₀ N q) :
    0 < weylB4 a₀ N q z :=
  distortedExtremalKerrB_pos_of_A_ne_zero hz.2.2

lemma isWeylPapapetrouTripleOn_weylRegDomain4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    IsWeylPapapetrouTripleOn (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q)
      (weylRegDomain4 a₀ N q) := by
  have hB_ne : ∀ z ∈ weylRegDomain4 a₀ N q, weylB4 a₀ N q z ≠ 0 :=
    fun z hz => ne_of_gt (weylB4_pos_of_mem_reg hz)
  have hEA_ne : ∀ z ∈ weylRegDomain4 a₀ N q, weylEU2_4 N q z * weylA4 a₀ N q z ≠ 0 :=
    fun z hz => mul_ne_zero (Real.exp_ne_zero _) hz.2.2
  refine
    { isOpen_V := isOpen_weylRegDomain4 a₀ N q
      smooth_f := (((contDiff_weylEU2_4 N q).mul (contDiff_weylA4 a₀ N q)).contDiffOn).div
        (contDiff_weylB4 a₀ N q).contDiffOn hB_ne
      smooth_w := (((contDiff_const.mul (contDiff_coord4 1)).mul
          (contDiff_weylCt4 a₀ N q)).contDiffOn).div
        (((contDiff_weylEU2_4 N q).mul (contDiff_weylA4 a₀ N q)).contDiffOn) hEA_ne
      smooth_M := ((contDiff_weylA4 a₀ N q).mul (contDiff_weylEV2_4 N q)).contDiffOn
      indep_f := fun z₁ z₂ h1 h2 => by simp [weylF4, weylEU2_4, weylU4, liftRY4, weylA4, weylB4, h1, h2]
      indep_w := fun z₁ z₂ h1 h2 => by simp [weylW4, weylCt4, weylEU2_4, weylU4, liftRY4, weylA4, h1, h2]
      indep_M := fun z₁ z₂ h1 h2 => by simp [weylM4, weylA4, weylEV2_4, weylV4, liftRY4, h1, h2]
      r_ne := fun z hz => hz.1
      y_abs := fun z hz => hz.2.1
      f_ne := fun z hz => div_ne_zero (hEA_ne z hz) (hB_ne z hz)
      M_ne := fun z hz => mul_ne_zero hz.2.2 (Real.exp_ne_zero _) }

lemma contDiffOn_weylPsi4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weylPsi4 a₀ N q) (weylRegDomain4 a₀ N q) :=
  (((contDiff_weylEU2_4 N q).mul (contDiff_weylJ4 a₀ N q)).contDiffOn).div
    (contDiff_weylB4 a₀ N q).contDiffOn
    (fun _ hz => ne_of_gt (weylB4_pos_of_mem_reg hz))

/-! ### 4. First derivatives of `(X, C, S, Â, B̂, C̃, Ĵ, e^{2U}, e^{2V})` -/

lemma pderiv4_weylXCS (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    let r := z 1
    let y := z 2
    let Ur := pderiv4 1 (weylU4 N q) z
    let Uy := pderiv4 2 (weylU4 N q) z
    let rPhir := y * r * Ur + (1 - y ^ 2) * Uy
    let Phiy := -(r * Ur) + y * Uy
    (r * pderiv4 1 (weylX4 a₀ N q) z = weylX4 a₀ N q z - 2 * a₀ * (1 - y ^ 2) * Phiy) ∧
    (pderiv4 2 (weylX4 a₀ N q) z = 2 * a₀ * rPhir) ∧
    (pderiv4 1 (weylC4 a₀ N q) z = 2 * weylS4 a₀ N q z * pderiv4 1 (weylPhi4 N q) z) ∧
    (r * pderiv4 1 (weylC4 a₀ N q) z = 2 * weylS4 a₀ N q z * rPhir) ∧
    (pderiv4 2 (weylC4 a₀ N q) z = 2 * weylS4 a₀ N q z * Phiy) ∧
    (pderiv4 1 (weylS4 a₀ N q) z = 2 * weylC4 a₀ N q z * pderiv4 1 (weylPhi4 N q) z) ∧
    (r * pderiv4 1 (weylS4 a₀ N q) z = 2 * weylC4 a₀ N q z * rPhir) ∧
    (pderiv4 2 (weylS4 a₀ N q) z = 2 * weylC4 a₀ N q z * Phiy) := by
  rcases weylPotentials4_pdes N q z with ⟨hPhir, hPhiy, hSigy, hSigr, _, _, _⟩
  have hdSig := (contDiff_weylSig4 N q).differentiable (by simp) z
  have hdPhi := (contDiff_weylPhi4 N q).differentiable (by simp) z
  have hdr := differentiableAt_coord4 1 z
  have hXr : pderiv4 1 (weylX4 a₀ N q) z = 1 + 2 * a₀ * pderiv4 1 (weylSig4 N q) z := by
    change pderiv4 1 (fun w' => w' 1 + 2 * a₀ * weylSig4 N q w') z = _
    rw [pderiv4_add hdr (hdSig.const_mul _) 1, pderiv4_coord 1 1 z,
      pderiv4_const_mul hdSig (2 * a₀) 1]; simp
  have hXy : pderiv4 2 (weylX4 a₀ N q) z = 2 * a₀ * pderiv4 2 (weylSig4 N q) z := by
    change pderiv4 2 (fun w' => w' 1 + 2 * a₀ * weylSig4 N q w') z = _
    rw [pderiv4_add hdr (hdSig.const_mul _) 2, pderiv4_coord 2 1 z,
      pderiv4_const_mul hdSig (2 * a₀) 2]; simp
  have hC_p : ∀ μ : Fin 4,
      pderiv4 μ (weylC4 a₀ N q) z = 2 * weylS4 a₀ N q z * pderiv4 μ (weylPhi4 N q) z := by
    intro μ
    change pderiv4 μ (fun w' => (1 / 2 : ℝ) * a₀ *
      (Real.exp (2 * weylPhi4 N q w') + Real.exp ((-2) * weylPhi4 N q w'))) z = _
    have hd2 : DifferentiableAt ℝ (fun w' => 2 * weylPhi4 N q w') z := hdPhi.const_mul 2
    have hdm2 : DifferentiableAt ℝ (fun w' => (-2 : ℝ) * weylPhi4 N q w') z := hdPhi.const_mul (-2)
    have hde1 : DifferentiableAt ℝ (fun w' => Real.exp (2 * weylPhi4 N q w')) z :=
      (Real.differentiable_exp.differentiableAt).comp z hd2
    have hde2 : DifferentiableAt ℝ (fun w' => Real.exp ((-2 : ℝ) * weylPhi4 N q w')) z :=
      (Real.differentiable_exp.differentiableAt).comp z hdm2
    rw [pderiv4_const_mul (hde1.fun_add hde2) ((1 / 2 : ℝ) * a₀) μ,
      pderiv4_add hde1 hde2 μ, pderiv4_exp hd2 μ, pderiv4_exp hdm2 μ,
      pderiv4_const_mul hdPhi 2 μ, pderiv4_const_mul hdPhi (-2) μ]
    dsimp [weylS4, weylErnstS, weylPhi4, liftRY4]; ring
  have hS_p : ∀ μ : Fin 4,
      pderiv4 μ (weylS4 a₀ N q) z = 2 * weylC4 a₀ N q z * pderiv4 μ (weylPhi4 N q) z := by
    intro μ
    change pderiv4 μ (fun w' => (1 / 2 : ℝ) * a₀ *
      (Real.exp (2 * weylPhi4 N q w') - Real.exp ((-2) * weylPhi4 N q w'))) z = _
    have hd2 : DifferentiableAt ℝ (fun w' => 2 * weylPhi4 N q w') z := hdPhi.const_mul 2
    have hdm2 : DifferentiableAt ℝ (fun w' => (-2 : ℝ) * weylPhi4 N q w') z := hdPhi.const_mul (-2)
    have hde1 : DifferentiableAt ℝ (fun w' => Real.exp (2 * weylPhi4 N q w')) z :=
      (Real.differentiable_exp.differentiableAt).comp z hd2
    have hde2 : DifferentiableAt ℝ (fun w' => Real.exp ((-2 : ℝ) * weylPhi4 N q w')) z :=
      (Real.differentiable_exp.differentiableAt).comp z hdm2
    rw [pderiv4_const_mul (hde1.fun_sub hde2) ((1 / 2 : ℝ) * a₀) μ,
      pderiv4_sub hde1 hde2 μ, pderiv4_exp hd2 μ, pderiv4_exp hdm2 μ,
      pderiv4_const_mul hdPhi 2 μ, pderiv4_const_mul hdPhi (-2) μ]
    dsimp [weylC4, weylErnstC, weylPhi4, liftRY4]; ring
  dsimp only
  refine ⟨?_, ?_, hC_p 1, ?_, ?_, hS_p 1, ?_, ?_⟩
  · have hXdef : weylX4 a₀ N q z = z 1 + 2 * a₀ * weylSig4 N q z := rfl
    rw [hXr, hXdef]
    linear_combination 2 * a₀ * hSigr + (-2 * a₀ * (1 - (z 2) ^ 2)) * hPhiy
  · rw [hXy, hSigy, hPhir]
  · rw [hC_p 1]; linear_combination 2 * weylS4 a₀ N q z * hPhir
  · rw [hC_p 2, hPhiy]
  · rw [hS_p 1]; linear_combination 2 * weylC4 a₀ N q z * hPhir
  · rw [hS_p 2, hPhiy]

lemma pderiv4_weylEU2_EV2 (N : ℕ) (q : ℕ → ℝ) (z : Vec4) (μ : Fin 4) :
    pderiv4 μ (weylEU2_4 N q) z = 2 * pderiv4 μ (weylU4 N q) z * weylEU2_4 N q z ∧
    pderiv4 μ (weylEV2_4 N q) z = 2 * pderiv4 μ (weylV4 N q) z * weylEV2_4 N q z := by
  have hdU := (contDiff_weylU4 N q).differentiable (by simp) z
  have hdV := (contDiff_weylV4 N q).differentiable (by simp) z
  refine ⟨?_, ?_⟩
  · change pderiv4 μ (fun w' => Real.exp (2 * weylU4 N q w')) z = _
    rw [pderiv4_exp (hdU.const_mul 2) μ, pderiv4_const_mul hdU 2 μ]
    dsimp [weylEU2_4]; ring
  · change pderiv4 μ (fun w' => Real.exp (2 * weylV4 N q w')) z = _
    rw [pderiv4_exp (hdV.const_mul 2) μ, pderiv4_const_mul hdV 2 μ]
    dsimp [weylEV2_4]; ring

lemma pderiv4_weylABJCt (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    let r := z 1
    let y := z 2
    let X := weylX4 a₀ N q z
    let C := weylC4 a₀ N q z
    let S := weylS4 a₀ N q z
    let rPhir := y * r * pderiv4 1 (weylU4 N q) z + (1 - y ^ 2) * pderiv4 2 (weylU4 N q) z
    let Phiy := -(r * pderiv4 1 (weylU4 N q) z) + y * pderiv4 2 (weylU4 N q) z
    let rXr := X - 2 * a₀ * (1 - y ^ 2) * Phiy
    let Xy := 2 * a₀ * rPhir
    let rCr := 2 * S * rPhir
    let Cy := 2 * S * Phiy
    let rSr := 2 * C * rPhir
    let Sy := 2 * C * Phiy
    (r * pderiv4 1 (weylA4 a₀ N q) z = 2 * X * rXr - 2 * (1 - y ^ 2) * C * rCr) ∧
    (pderiv4 2 (weylA4 a₀ N q) z = 2 * X * Xy + 2 * y * C ^ 2 - 2 * (1 - y ^ 2) * C * Cy) ∧
    (r * pderiv4 1 (weylB4 a₀ N q) z =
      2 * (X + a₀) * rXr + 2 * (y * C + S) * (y * rCr + rSr)) ∧
    (pderiv4 2 (weylB4 a₀ N q) z =
      2 * (X + a₀) * Xy + 2 * (y * C + S) * (C + y * Cy + Sy)) ∧
    (r * pderiv4 1 (fun w' => w' 1 * weylCt4 a₀ N q w') z =
      r * weylCt4 a₀ N q z +
        r * (a₀ * (1 - y ^ 2) * rCr + rXr * (C + y * S) + X * (rCr + y * rSr))) ∧
    (pderiv4 2 (fun w' => w' 1 * weylCt4 a₀ N q w') z =
      r * (-2 * a₀ * y * C + a₀ * (1 - y ^ 2) * Cy + Xy * (C + y * S) +
        X * (Cy + S + y * Sy))) ∧
    (r * pderiv4 1 (weylJ4 a₀ N q) z = 2 * rXr * S + 2 * X * rSr - 2 * a₀ * y * rCr) ∧
    (pderiv4 2 (weylJ4 a₀ N q) z = 2 * Xy * S + 2 * X * Sy - 2 * a₀ * C - 2 * a₀ * y * Cy) := by
  rcases pderiv4_weylXCS a₀ N q z with ⟨hrXr, hXy, _, hrCr, hCy, _, hrSr, hSy⟩
  have hdX := (contDiff_weylX4 a₀ N q).differentiable (by simp) z
  have hdC := (contDiff_weylC4 a₀ N q).differentiable (by simp) z
  have hdS := (contDiff_weylS4 a₀ N q).differentiable (by simp) z
  have hdCt := (contDiff_weylCt4 a₀ N q).differentiable (by simp) z
  have hdr := differentiableAt_coord4 1 z
  have hdy := differentiableAt_coord4 2 z
  have h1my2 : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
    (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
  have h1my2_1 : pderiv4 1 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = 0 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 1, pderiv4_const,
      pderiv4_sq hdy 1, pderiv4_coord 1 2 z]; simp
  have h1my2_2 : pderiv4 2 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = -2 * z 2 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, pderiv4_coord 2 2 z]; simp
  have hBfn : weylB4 a₀ N q = fun w' =>
      (weylX4 a₀ N q w' + a₀) ^ 2 + (w' 2 * weylC4 a₀ N q w' + weylS4 a₀ N q w') ^ 2 := by
    ext w'; exact distortedExtremalKerrB_eq_Bh a₀ N q (w' 1) (w' 2)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change z 1 * pderiv4 1 (fun w' => (weylX4 a₀ N q w') ^ 2 -
      (1 - (w' 2) ^ 2) * (weylC4 a₀ N q w') ^ 2) z = _
    rw [pderiv4_sub (hdX.fun_pow 2) (h1my2.fun_mul (hdC.fun_pow 2)) 1,
      pderiv4_sq hdX 1, pderiv4_mul h1my2 (hdC.fun_pow 2) 1, h1my2_1, pderiv4_sq hdC 1]
    linear_combination 2 * weylX4 a₀ N q z * hrXr - 2 * (1 - (z 2) ^ 2) * weylC4 a₀ N q z * hrCr
  · change pderiv4 2 (fun w' => (weylX4 a₀ N q w') ^ 2 -
      (1 - (w' 2) ^ 2) * (weylC4 a₀ N q w') ^ 2) z = _
    rw [pderiv4_sub (hdX.fun_pow 2) (h1my2.fun_mul (hdC.fun_pow 2)) 2,
      pderiv4_sq hdX 2, pderiv4_mul h1my2 (hdC.fun_pow 2) 2, h1my2_2, pderiv4_sq hdC 2,
      hXy, hCy]; ring
  · rw [hBfn, pderiv4_add ((hdX.add_const a₀).fun_pow 2)
      (((hdy.fun_mul hdC).fun_add hdS).fun_pow 2) 1,
      pderiv4_sq (hdX.add_const a₀) 1, pderiv4_add hdX (differentiableAt_const a₀) 1, pderiv4_const,
      pderiv4_sq ((hdy.fun_mul hdC).fun_add hdS) 1,
      pderiv4_add (hdy.fun_mul hdC) hdS 1, pderiv4_mul hdy hdC 1, pderiv4_coord 1 2 z]
    simp only [ ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, zero_add, add_zero]
    linear_combination 2 * (weylX4 a₀ N q z + a₀) * hrXr +
      2 * (z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) * (z 2 * hrCr + hrSr)
  · rw [hBfn, pderiv4_add ((hdX.add_const a₀).fun_pow 2)
      (((hdy.fun_mul hdC).fun_add hdS).fun_pow 2) 2,
      pderiv4_sq (hdX.add_const a₀) 2, pderiv4_add hdX (differentiableAt_const a₀) 2, pderiv4_const,
      pderiv4_sq ((hdy.fun_mul hdC).fun_add hdS) 2,
      pderiv4_add (hdy.fun_mul hdC) hdS 2, pderiv4_mul hdy hdC 2, pderiv4_coord 2 2 z,
      hXy, hCy, hSy]
    simp only [↓reduceIte]; ring
  · rw [pderiv4_mul hdr hdCt 1, pderiv4_coord 1 1 z]
    simp only [↓reduceIte, one_mul]
    have hCt_1 : z 1 * pderiv4 1 (weylCt4 a₀ N q) z =
        a₀ * (1 - (z 2) ^ 2) * (2 * weylS4 a₀ N q z *
          (z 2 * (z 1) * pderiv4 1 (weylU4 N q) z + (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) +
        (weylX4 a₀ N q z - 2 * a₀ * (1 - (z 2) ^ 2) *
          (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) *
          (weylC4 a₀ N q z + z 2 * weylS4 a₀ N q z) +
        weylX4 a₀ N q z * (2 * weylS4 a₀ N q z *
          (z 2 * (z 1) * pderiv4 1 (weylU4 N q) z + (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z) +
          z 2 * (2 * weylC4 a₀ N q z *
            (z 2 * (z 1) * pderiv4 1 (weylU4 N q) z + (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z))) := by
      change z 1 * pderiv4 1 (fun w' => a₀ * (1 - (w' 2) ^ 2) * weylC4 a₀ N q w' +
        weylX4 a₀ N q w' * (weylC4 a₀ N q w' + w' 2 * weylS4 a₀ N q w')) z = _
      rw [pderiv4_add ((h1my2.const_mul a₀).fun_mul hdC)
          (hdX.fun_mul (hdC.fun_add (hdy.fun_mul hdS))) 1,
        pderiv4_mul (h1my2.const_mul a₀) hdC 1, pderiv4_const_mul h1my2 a₀ 1, h1my2_1,
        pderiv4_mul hdX (hdC.fun_add (hdy.fun_mul hdS)) 1,
        pderiv4_add hdC (hdy.fun_mul hdS) 1, pderiv4_mul hdy hdS 1, pderiv4_coord 1 2 z]
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul, zero_add]
      linear_combination a₀ * (1 - (z 2) ^ 2) * hrCr +
        (weylC4 a₀ N q z + z 2 * weylS4 a₀ N q z) * hrXr +
        weylX4 a₀ N q z * (hrCr + z 2 * hrSr)
    linear_combination z 1 * hCt_1
  · rw [pderiv4_mul hdr hdCt 2, pderiv4_coord 2 1 z]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, zero_add]
    have hCt_2 : pderiv4 2 (weylCt4 a₀ N q) z =
        -2 * a₀ * z 2 * weylC4 a₀ N q z +
        a₀ * (1 - (z 2) ^ 2) * pderiv4 2 (weylC4 a₀ N q) z +
        pderiv4 2 (weylX4 a₀ N q) z * (weylC4 a₀ N q z + z 2 * weylS4 a₀ N q z) +
        weylX4 a₀ N q z *
          (pderiv4 2 (weylC4 a₀ N q) z + weylS4 a₀ N q z + z 2 * pderiv4 2 (weylS4 a₀ N q) z) := by
      change pderiv4 2 (fun w' => a₀ * (1 - (w' 2) ^ 2) * weylC4 a₀ N q w' +
        weylX4 a₀ N q w' * (weylC4 a₀ N q w' + w' 2 * weylS4 a₀ N q w')) z = _
      rw [pderiv4_add ((h1my2.const_mul a₀).fun_mul hdC)
          (hdX.fun_mul (hdC.fun_add (hdy.fun_mul hdS))) 2,
        pderiv4_mul (h1my2.const_mul a₀) hdC 2, pderiv4_const_mul h1my2 a₀ 2, h1my2_2,
        pderiv4_mul hdX (hdC.fun_add (hdy.fun_mul hdS)) 2,
        pderiv4_add hdC (hdy.fun_mul hdS) 2, pderiv4_mul hdy hdS 2, pderiv4_coord 2 2 z]
      simp only [↓reduceIte]; ring
    rw [hCt_2, hXy, hCy, hSy]
  · change z 1 * pderiv4 1 (fun w' => 2 * weylX4 a₀ N q w' * weylS4 a₀ N q w' -
      2 * a₀ * w' 2 * weylC4 a₀ N q w') z = _
    rw [pderiv4_sub ((hdX.const_mul 2).fun_mul hdS)
        ((hdy.const_mul (2 * a₀)).fun_mul hdC) 1,
      pderiv4_mul (hdX.const_mul 2) hdS 1, pderiv4_const_mul hdX 2 1,
      pderiv4_mul (hdy.const_mul (2 * a₀)) hdC 1, pderiv4_const_mul hdy (2 * a₀) 1,
      pderiv4_coord 1 2 z]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul, zero_add]
    linear_combination 2 * weylS4 a₀ N q z * hrXr + 2 * weylX4 a₀ N q z * hrSr -
      2 * a₀ * z 2 * hrCr
  · change pderiv4 2 (fun w' => 2 * weylX4 a₀ N q w' * weylS4 a₀ N q w' -
      2 * a₀ * w' 2 * weylC4 a₀ N q w') z = _
    rw [pderiv4_sub ((hdX.const_mul 2).fun_mul hdS)
        ((hdy.const_mul (2 * a₀)).fun_mul hdC) 2,
      pderiv4_mul (hdX.const_mul 2) hdS 2, pderiv4_const_mul hdX 2 2,
      pderiv4_mul (hdy.const_mul (2 * a₀)) hdC 2, pderiv4_const_mul hdy (2 * a₀) 2,
      pderiv4_coord 2 2 z, hXy, hCy, hSy]
    simp only [↓reduceIte]; ring

/-! ### 5. Cauchy–Riemann twist relations, `wpErnstW = 0`, and first derivatives of `(f, ψ)` -/

lemma weyl_twist_cauchy_riemann {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {z : Vec4}
    (hz : z ∈ weylRegDomain4 a₀ N q) :
    ((weylF4 a₀ N q z) ^ 2 * pderiv4 1 (weylW4 a₀ N q) z =
      (1 - (z 2) ^ 2) * pderiv4 2 (weylPsi4 a₀ N q) z) ∧
    ((weylF4 a₀ N q z) ^ 2 * pderiv4 2 (weylW4 a₀ N q) z =
      -(z 1) ^ 2 * pderiv4 1 (weylPsi4 a₀ N q) z) := by
  have hr : z 1 ≠ 0 := hz.1
  have hAh : weylA4 a₀ N q z ≠ 0 := hz.2.2
  have hBh : weylB4 a₀ N q z ≠ 0 := ne_of_gt (weylB4_pos_of_mem_reg hz)
  have hEU : weylEU2_4 N q z ≠ 0 := Real.exp_ne_zero _
  have hEA : weylEU2_4 N q z * weylA4 a₀ N q z ≠ 0 := mul_ne_zero hEU hAh
  rcases pderiv4_weylABJCt a₀ N q z with
    ⟨hrDrA, hDyA, hrDrB, hDyB, hrDr_rCt, hDy_rCt, hrDrJ, hDyJ⟩
  have hdEU := (contDiff_weylEU2_4 N q).differentiable (by simp) z
  have hdA := (contDiff_weylA4 a₀ N q).differentiable (by simp) z
  have hdB := (contDiff_weylB4 a₀ N q).differentiable (by simp) z
  have hdJ := (contDiff_weylJ4 a₀ N q).differentiable (by simp) z
  have hdrCt : DifferentiableAt ℝ (fun w' : Vec4 => w' 1 * weylCt4 a₀ N q w') z :=
    (differentiableAt_coord4 1 z).fun_mul ((contDiff_weylCt4 a₀ N q).differentiable (by simp) z)
  have hEU1 := (pderiv4_weylEU2_EV2 N q z 1).1
  have hEU2 := (pderiv4_weylEU2_EV2 N q z 2).1
  have hCS := weylErnst_CS_sq a₀ N q (z 1) (z 2)
  have htw := ernst_twist_poly_identities a₀ (z 1) (z 2)
    (weylX4 a₀ N q z) (weylC4 a₀ N q z) (weylS4 a₀ N q z)
    (pderiv4 1 (weylU4 N q) z) (pderiv4 2 (weylU4 N q) z) hCS
  dsimp only at htw hrDrA hDyA hrDrB hDyB hrDr_rCt hDy_rCt hrDrJ hDyJ
  have hB_eq : weylB4 a₀ N q z =
      (weylX4 a₀ N q z + a₀) ^ 2 + (z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) ^ 2 :=
    distortedExtremalKerrB_eq_Bh a₀ N q (z 1) (z 2)
  have hA_eq : weylA4 a₀ N q z =
      (weylX4 a₀ N q z) ^ 2 - (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2 := rfl
  have hCt_eq : weylCt4 a₀ N q z =
      a₀ * (1 - (z 2) ^ 2) * weylC4 a₀ N q z +
        weylX4 a₀ N q z * (weylC4 a₀ N q z + z 2 * weylS4 a₀ N q z) := rfl
  have hJ_eq : weylJ4 a₀ N q z =
      2 * weylX4 a₀ N q z * weylS4 a₀ N q z - 2 * a₀ * z 2 * weylC4 a₀ N q z := rfl
  have hw_fn : weylW4 a₀ N q = fun w' =>
      2 * (w' 1 * weylCt4 a₀ N q w') / (weylEU2_4 N q w' * weylA4 a₀ N q w') := by
    ext w'; unfold weylW4; ring
  have hpsi_fn : weylPsi4 a₀ N q = fun w' =>
      (weylEU2_4 N q w' * weylJ4 a₀ N q w') / weylB4 a₀ N q w' := rfl
  have hcancel_f2 : ∀ num : ℝ,
      (weylF4 a₀ N q z) ^ 2 * (num / (weylEU2_4 N q z * weylA4 a₀ N q z) ^ 2) =
        num / (weylB4 a₀ N q z) ^ 2 := by
    intro num; unfold weylF4; field_simp [hBh, hEU, hAh]
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ hr
    have hwr : z 1 * pderiv4 1 (weylW4 a₀ N q) z =
        (2 * (z 1 * pderiv4 1 (fun w' => w' 1 * weylCt4 a₀ N q w') z) *
            (weylEU2_4 N q z * weylA4 a₀ N q z) -
          2 * (z 1 * weylCt4 a₀ N q z) *
            ((2 * (z 1 * pderiv4 1 (weylU4 N q) z) * weylEU2_4 N q z) * weylA4 a₀ N q z +
              weylEU2_4 N q z * (z 1 * pderiv4 1 (weylA4 a₀ N q) z))) /
          (weylEU2_4 N q z * weylA4 a₀ N q z) ^ 2 := by
      rw [hw_fn, pderiv4_div (hdrCt.const_mul 2) (hdEU.fun_mul hdA) hEA 1,
        pderiv4_const_mul hdrCt 2 1, pderiv4_mul hdEU hdA 1, hEU1]
      field_simp [hEA]
    have hpsiy : pderiv4 2 (weylPsi4 a₀ N q) z =
        (((2 * pderiv4 2 (weylU4 N q) z * weylEU2_4 N q z) * weylJ4 a₀ N q z +
            weylEU2_4 N q z * pderiv4 2 (weylJ4 a₀ N q) z) * weylB4 a₀ N q z -
          (weylEU2_4 N q z * weylJ4 a₀ N q z) * pderiv4 2 (weylB4 a₀ N q) z) /
          (weylB4 a₀ N q z) ^ 2 := by
      rw [hpsi_fn, pderiv4_div (hdEU.fun_mul hdJ) hdB hBh 2, pderiv4_mul hdEU hdJ 2, hEU2]
    have hlhs : z 1 * ((weylF4 a₀ N q z) ^ 2 * pderiv4 1 (weylW4 a₀ N q) z) =
        (weylF4 a₀ N q z) ^ 2 * (z 1 * pderiv4 1 (weylW4 a₀ N q) z) := by ring
    rw [hlhs, hwr, hcancel_f2, hpsiy]
    rw [hrDr_rCt, hrDrA, hDyJ, hDyB]
    have htw1 := htw.1
    rw [← hA_eq, ← hB_eq, ← hCt_eq, ← hJ_eq] at htw1
    have hB2_ne : (weylB4 a₀ N q z) ^ 2 ≠ 0 := pow_ne_zero 2 hBh
    apply mul_right_cancel₀ hB2_ne
    have h1 : ∀ a b c : ℝ, a * (b * (c / (weylB4 a₀ N q z) ^ 2)) * (weylB4 a₀ N q z) ^ 2 =
        a * b * (c / (weylB4 a₀ N q z) ^ 2 * (weylB4 a₀ N q z) ^ 2) := by intros; ring
    rw [div_mul_cancel₀ _ hB2_ne, h1, div_mul_cancel₀ _ hB2_ne]
    linear_combination weylEU2_4 N q z * htw1
  · have hwy : pderiv4 2 (weylW4 a₀ N q) z =
        (2 * pderiv4 2 (fun w' => w' 1 * weylCt4 a₀ N q w') z *
            (weylEU2_4 N q z * weylA4 a₀ N q z) -
          2 * (z 1 * weylCt4 a₀ N q z) *
            ((2 * pderiv4 2 (weylU4 N q) z * weylEU2_4 N q z) * weylA4 a₀ N q z +
              weylEU2_4 N q z * pderiv4 2 (weylA4 a₀ N q) z)) /
          (weylEU2_4 N q z * weylA4 a₀ N q z) ^ 2 := by
      rw [hw_fn, pderiv4_div (hdrCt.const_mul 2) (hdEU.fun_mul hdA) hEA 2,
        pderiv4_const_mul hdrCt 2 2, pderiv4_mul hdEU hdA 2, hEU2]
    have hpsir : z 1 * pderiv4 1 (weylPsi4 a₀ N q) z =
        (((2 * (z 1 * pderiv4 1 (weylU4 N q) z) * weylEU2_4 N q z) * weylJ4 a₀ N q z +
            weylEU2_4 N q z * (z 1 * pderiv4 1 (weylJ4 a₀ N q) z)) * weylB4 a₀ N q z -
          (weylEU2_4 N q z * weylJ4 a₀ N q z) * (z 1 * pderiv4 1 (weylB4 a₀ N q) z)) /
          (weylB4 a₀ N q z) ^ 2 := by
      rw [hpsi_fn, pderiv4_div (hdEU.fun_mul hdJ) hdB hBh 1, pderiv4_mul hdEU hdJ 1, hEU1]
      field_simp [hBh]
    have hrhs : -(z 1) ^ 2 * pderiv4 1 (weylPsi4 a₀ N q) z =
        -(z 1) * (z 1 * pderiv4 1 (weylPsi4 a₀ N q) z) := by ring
    rw [hrhs, hwy, hcancel_f2, hpsir]
    rw [hDy_rCt, hDyA, hrDrJ, hrDrB]
    have htw2 := htw.2
    rw [← hA_eq, ← hB_eq, ← hCt_eq, ← hJ_eq] at htw2
    have hB2_ne : (weylB4 a₀ N q z) ^ 2 ≠ 0 := pow_ne_zero 2 hBh
    apply mul_right_cancel₀ hB2_ne
    have h2 : ∀ a c : ℝ, a * (c / (weylB4 a₀ N q z) ^ 2) * (weylB4 a₀ N q z) ^ 2 =
        a * (c / (weylB4 a₀ N q z) ^ 2 * (weylB4 a₀ N q z) ^ 2) := by intros; ring
    rw [div_mul_cancel₀ _ hB2_ne, h2, div_mul_cancel₀ _ hB2_ne]
    linear_combination weylEU2_4 N q z * htw2

theorem wpErnstW_weyl_eq_zero {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {z : Vec4}
    (hz : z ∈ weylRegDomain4 a₀ N q) :
    wpErnstW (weylF4 a₀ N q) (weylW4 a₀ N q) z = 0 := by
  have hT := isWeylPapapetrouTripleOn_weylRegDomain4 a₀ N q
  have hpsi_cd := (contDiffOn_weylPsi4 a₀ N q).contDiffAt (hT.isOpen_V.mem_nhds hz)
  have hcomm : pderiv4 1 (pderiv4 2 (weylPsi4 a₀ N q)) z =
      pderiv4 2 (pderiv4 1 (weylPsi4 a₀ N q)) z :=
    pderiv4_comm 1 2 (hpsi_cd.of_le (by simp))
  have hdf : DifferentiableAt ℝ (weylF4 a₀ N q) z :=
    (hT.smooth_f.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdw : DifferentiableAt ℝ (weylW4 a₀ N q) z :=
    (hT.smooth_w.contDiffAt (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_wr : DifferentiableAt ℝ (pderiv4 1 (weylW4 a₀ N q)) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V hT.smooth_w).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_wy : DifferentiableAt ℝ (pderiv4 2 (weylW4 a₀ N q)) z :=
    ((contDiffOn_pderiv4_top 2 hT.isOpen_V hT.smooth_w).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_psir : DifferentiableAt ℝ (pderiv4 1 (weylPsi4 a₀ N q)) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V (contDiffOn_weylPsi4 a₀ N q)).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hd_psiy : DifferentiableAt ℝ (pderiv4 2 (weylPsi4 a₀ N q)) z :=
    ((contDiffOn_pderiv4_top 2 hT.isOpen_V (contDiffOn_weylPsi4 a₀ N q)).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hev1 : (fun w' => (weylF4 a₀ N q w') ^ 2 * pderiv4 1 (weylW4 a₀ N q) w') =ᶠ[𝓝 z]
      (fun w' => (1 - (w' 2) ^ 2) * pderiv4 2 (weylPsi4 a₀ N q) w') := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with w' hw'
    exact (weyl_twist_cauchy_riemann hw').1
  have hev2 : (fun w' => (weylF4 a₀ N q w') ^ 2 * pderiv4 2 (weylW4 a₀ N q) w') =ᶠ[𝓝 z]
      (fun w' => -(w' 1) ^ 2 * pderiv4 1 (weylPsi4 a₀ N q) w') := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with w' hw'
    exact (weyl_twist_cauchy_riemann hw').2
  have h1 : 2 * weylF4 a₀ N q z * pderiv4 1 (weylF4 a₀ N q) z * pderiv4 1 (weylW4 a₀ N q) z +
      (weylF4 a₀ N q z) ^ 2 * pderiv4 1 (pderiv4 1 (weylW4 a₀ N q)) z =
      (1 - (z 2) ^ 2) * pderiv4 1 (pderiv4 2 (weylPsi4 a₀ N q)) z := by
    have hl : pderiv4 1 (fun w' => (weylF4 a₀ N q w') ^ 2 * pderiv4 1 (weylW4 a₀ N q) w') z =
        2 * weylF4 a₀ N q z * pderiv4 1 (weylF4 a₀ N q) z * pderiv4 1 (weylW4 a₀ N q) z +
          (weylF4 a₀ N q z) ^ 2 * pderiv4 1 (pderiv4 1 (weylW4 a₀ N q)) z := by
      rw [pderiv4_mul (hdf.fun_pow 2) hd_wr 1, pderiv4_sq hdf 1]
    have h1my2 : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
      (differentiableAt_const 1).fun_sub ((differentiableAt_coord4 2 z).fun_pow 2)
    have hr_lhs := pderiv4_eq_of_eventuallyEq hev1 1
    rw [hl, pderiv4_mul h1my2 hd_psiy 1,
      pderiv4_sub (differentiableAt_const 1) ((differentiableAt_coord4 2 z).fun_pow 2) 1,
      pderiv4_const, pderiv4_sq (differentiableAt_coord4 2 z) 1, pderiv4_coord 1 2 z] at hr_lhs
    simpa using hr_lhs
  have h2 : 2 * weylF4 a₀ N q z * pderiv4 2 (weylF4 a₀ N q) z * pderiv4 2 (weylW4 a₀ N q) z +
      (weylF4 a₀ N q z) ^ 2 * pderiv4 2 (pderiv4 2 (weylW4 a₀ N q)) z =
      -(z 1) ^ 2 * pderiv4 2 (pderiv4 1 (weylPsi4 a₀ N q)) z := by
    have hl : pderiv4 2 (fun w' => (weylF4 a₀ N q w') ^ 2 * pderiv4 2 (weylW4 a₀ N q) w') z =
        2 * weylF4 a₀ N q z * pderiv4 2 (weylF4 a₀ N q) z * pderiv4 2 (weylW4 a₀ N q) z +
          (weylF4 a₀ N q z) ^ 2 * pderiv4 2 (pderiv4 2 (weylW4 a₀ N q)) z := by
      rw [pderiv4_mul (hdf.fun_pow 2) hd_wy 2, pderiv4_sq hdf 2]
    have hmr2 : DifferentiableAt ℝ (fun w' : Vec4 => -(w' 1) ^ 2) z :=
      ((differentiableAt_coord4 1 z).fun_pow 2).fun_neg
    have hr_lhs := pderiv4_eq_of_eventuallyEq hev2 2
    rw [hl, pderiv4_mul hmr2 hd_psir 2, pderiv4_neg 2,
      pderiv4_sq (differentiableAt_coord4 1 z) 2, pderiv4_coord 2 1 z] at hr_lhs
    simpa using hr_lhs
  unfold wpErnstW
  rw [h1, h2, hcomm]; ring

lemma pderiv4_weylF4_Psi4 {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {z : Vec4}
    (hBpos : 0 < weylB4 a₀ N q z) :
    (z 1 * pderiv4 1 (weylF4 a₀ N q) z =
      weylEU2_4 N q z *
        (weylWr0_4 a₀ N q z * weylB2re4 a₀ N q z +
         weylWr1_4 a₀ N q z * weylB2im4 a₀ N q z) / (weylB4 a₀ N q z) ^ 2) ∧
    (z 1 * pderiv4 1 (weylPsi4 a₀ N q) z =
      weylEU2_4 N q z *
        (weylWr1_4 a₀ N q z * weylB2re4 a₀ N q z -
         weylWr0_4 a₀ N q z * weylB2im4 a₀ N q z) / (weylB4 a₀ N q z) ^ 2) ∧
    (pderiv4 2 (weylF4 a₀ N q) z =
      weylEU2_4 N q z *
        (weylWy0_4 a₀ N q z * weylB2re4 a₀ N q z +
         weylWy1_4 a₀ N q z * weylB2im4 a₀ N q z) / (weylB4 a₀ N q z) ^ 2) ∧
    (pderiv4 2 (weylPsi4 a₀ N q) z =
      weylEU2_4 N q z *
        (weylWy1_4 a₀ N q z * weylB2re4 a₀ N q z -
         weylWy0_4 a₀ N q z * weylB2im4 a₀ N q z) / (weylB4 a₀ N q z) ^ 2) := by
  have hBh : weylB4 a₀ N q z ≠ 0 := ne_of_gt hBpos
  rcases pderiv4_weylABJCt a₀ N q z with
    ⟨hrDrA, hDyA, hrDrB, hDyB, _, _, hrDrJ, hDyJ⟩
  dsimp only at hrDrA hDyA hrDrB hDyB hrDrJ hDyJ
  have hdEU := (contDiff_weylEU2_4 N q).differentiable (by simp) z
  have hdA := (contDiff_weylA4 a₀ N q).differentiable (by simp) z
  have hdB := (contDiff_weylB4 a₀ N q).differentiable (by simp) z
  have hdJ := (contDiff_weylJ4 a₀ N q).differentiable (by simp) z
  have hEU1 := (pderiv4_weylEU2_EV2 N q z 1).1
  have hEU2 := (pderiv4_weylEU2_EV2 N q z 2).1
  have hCS : (weylC4 a₀ N q z) ^ 2 - (weylS4 a₀ N q z) ^ 2 - a₀ ^ 2 = 0 :=
    weylErnst_CS_sq a₀ N q (z 1) (z 2)
  have hW := ernst_W_numerators_eq a₀ (z 1) (z 2)
    (weylX4 a₀ N q z) (weylC4 a₀ N q z) (weylS4 a₀ N q z)
    (pderiv4 1 (weylU4 N q) z) (pderiv4 2 (weylU4 N q) z) hCS
  dsimp only at hW
  rcases hW with ⟨hWr0, hWr1, hWy0, hWy1⟩
  have hB_eq : weylB4 a₀ N q z =
      (weylX4 a₀ N q z + a₀) ^ 2 + (z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) ^ 2 :=
    distortedExtremalKerrB_eq_Bh a₀ N q (z 1) (z 2)
  have hA_eq : weylA4 a₀ N q z =
      (weylX4 a₀ N q z) ^ 2 - (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2 := rfl
  have hJ_eq : weylJ4 a₀ N q z =
      2 * weylX4 a₀ N q z * weylS4 a₀ N q z - 2 * a₀ * z 2 * weylC4 a₀ N q z := rfl
  have hf_fn : weylF4 a₀ N q = fun w' =>
      (weylEU2_4 N q w' * weylA4 a₀ N q w') / weylB4 a₀ N q w' := rfl
  have hpsi_fn : weylPsi4 a₀ N q = fun w' =>
      (weylEU2_4 N q w' * weylJ4 a₀ N q w') / weylB4 a₀ N q w' := rfl
  unfold weylWr0_4 weylWr1_4 weylWy0_4 weylWy1_4 weylAp4 weylB2re4 weylB2im4 weylB1_4 weylB2_4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf_fn, pderiv4_div (hdEU.fun_mul hdA) hdB hBh 1, pderiv4_mul hdEU hdA 1, hEU1]
    field_simp [hBh]
    have hnum :
        (2 * (z 1 * pderiv4 1 (weylU4 N q) z) * weylA4 a₀ N q z + z 1 * pderiv4 1 (weylA4 a₀ N q) z) *
            weylB4 a₀ N q z -
          weylA4 a₀ N q z * (z 1 * pderiv4 1 (weylB4 a₀ N q) z) =
        2 * (z 1 * pderiv4 1 (weylU4 N q) z *
            ((weylX4 a₀ N q z) ^ 2 + (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2) +
          a₀ * weylX4 a₀ N q z) *
          ((weylX4 a₀ N q z + a₀) ^ 2 - (-(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z)) ^ 2) +
        2 * weylX4 a₀ N q z *
          (2 * weylC4 a₀ N q z * (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z - weylS4 a₀ N q z) *
          (2 * (weylX4 a₀ N q z + a₀) * (-(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z))) := by
      rw [hrDrA, hrDrB, hA_eq, hB_eq]
      linear_combination
        2 * (2 * (weylC4 a₀ N q z) ^ 2 * pderiv4 2 (weylU4 N q) z * (z 2) ^ 5 -
          4 * (weylC4 a₀ N q z) ^ 2 * pderiv4 2 (weylU4 N q) z * (z 2) ^ 3 +
          2 * (weylC4 a₀ N q z) ^ 2 * pderiv4 2 (weylU4 N q) z * z 2 -
          2 * (weylC4 a₀ N q z) ^ 2 * (z 1 * pderiv4 1 (weylU4 N q) z) * (z 2) ^ 4 +
          2 * (weylC4 a₀ N q z) ^ 2 * (z 1 * pderiv4 1 (weylU4 N q) z) * (z 2) ^ 2 +
          2 * weylC4 a₀ N q z * weylS4 a₀ N q z * pderiv4 2 (weylU4 N q) z * (z 2) ^ 4 -
          4 * weylC4 a₀ N q z * weylS4 a₀ N q z * pderiv4 2 (weylU4 N q) z * (z 2) ^ 2 +
          2 * weylC4 a₀ N q z * weylS4 a₀ N q z * pderiv4 2 (weylU4 N q) z -
          2 * weylC4 a₀ N q z * weylS4 a₀ N q z * (z 1 * pderiv4 1 (weylU4 N q) z) * (z 2) ^ 3 +
          2 * weylC4 a₀ N q z * weylS4 a₀ N q z * (z 1 * pderiv4 1 (weylU4 N q) z) * z 2 -
          2 * pderiv4 2 (weylU4 N q) z * (weylX4 a₀ N q z) ^ 2 * (z 2) ^ 3 +
          2 * pderiv4 2 (weylU4 N q) z * (weylX4 a₀ N q z) ^ 2 * z 2 -
          2 * pderiv4 2 (weylU4 N q) z * weylX4 a₀ N q z * a₀ * (z 2) ^ 3 +
          2 * pderiv4 2 (weylU4 N q) z * weylX4 a₀ N q z * a₀ * z 2 +
          2 * (weylX4 a₀ N q z) ^ 2 * (z 1 * pderiv4 1 (weylU4 N q) z) * (z 2) ^ 2 -
          2 * (weylX4 a₀ N q z) ^ 2 * (z 1 * pderiv4 1 (weylU4 N q) z) +
          (weylX4 a₀ N q z) ^ 2 +
          2 * weylX4 a₀ N q z * a₀ * (z 1 * pderiv4 1 (weylU4 N q) z) * (z 2) ^ 2 -
          2 * weylX4 a₀ N q z * a₀ * (z 1 * pderiv4 1 (weylU4 N q) z) +
          weylX4 a₀ N q z * a₀) * hCS
    linear_combination weylEU2_4 N q z * hnum
  · rw [hpsi_fn, pderiv4_div (hdEU.fun_mul hdJ) hdB hBh 1, pderiv4_mul hdEU hdJ 1, hEU1]
    field_simp [hBh]
    have hnum :
        (2 * (z 1 * pderiv4 1 (weylU4 N q) z) * weylJ4 a₀ N q z + z 1 * pderiv4 1 (weylJ4 a₀ N q) z) *
            weylB4 a₀ N q z -
          weylJ4 a₀ N q z * (z 1 * pderiv4 1 (weylB4 a₀ N q) z) =
        2 * weylX4 a₀ N q z *
          (2 * weylC4 a₀ N q z * (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z - weylS4 a₀ N q z) *
          ((weylX4 a₀ N q z + a₀) ^ 2 - (-(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z)) ^ 2) -
        2 * (z 1 * pderiv4 1 (weylU4 N q) z *
            ((weylX4 a₀ N q z) ^ 2 + (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2) +
          a₀ * weylX4 a₀ N q z) *
          (2 * (weylX4 a₀ N q z + a₀) * (-(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z))) := by
      rw [hrDrJ, hrDrB, hJ_eq, hB_eq, ← hWr0, ← hWr1]; ring
    linear_combination weylEU2_4 N q z * hnum
  · rw [hf_fn, pderiv4_div (hdEU.fun_mul hdA) hdB hBh 2, pderiv4_mul hdEU hdA 2, hEU2]
    field_simp [hBh]
    have hnum :
        (2 * pderiv4 2 (weylU4 N q) z * weylA4 a₀ N q z + pderiv4 2 (weylA4 a₀ N q) z) *
            weylB4 a₀ N q z -
          weylA4 a₀ N q z * pderiv4 2 (weylB4 a₀ N q) z =
        2 * (pderiv4 2 (weylU4 N q) z *
            ((weylX4 a₀ N q z) ^ 2 + (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2) -
          weylC4 a₀ N q z * weylS4 a₀ N q z) *
          ((weylX4 a₀ N q z + a₀) ^ 2 - (-(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z)) ^ 2) +
        (-2 * weylC4 a₀ N q z) *
          (2 * z 1 * pderiv4 1 (weylU4 N q) z * weylX4 a₀ N q z + a₀) *
          (2 * (weylX4 a₀ N q z + a₀) * (-(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z))) := by
      rw [hDyA, hDyB, hA_eq, hB_eq]
      linear_combination
        -2 * (2 * (weylC4 a₀ N q z) ^ 2 * pderiv4 2 (weylU4 N q) z * (z 2) ^ 4 -
          2 * (weylC4 a₀ N q z) ^ 2 * pderiv4 2 (weylU4 N q) z * (z 2) ^ 2 -
          2 * (weylC4 a₀ N q z) ^ 2 * (z 1 * pderiv4 1 (weylU4 N q) z) * (z 2) ^ 3 +
          2 * (weylC4 a₀ N q z) ^ 2 * (z 1 * pderiv4 1 (weylU4 N q) z) * z 2 -
          (weylC4 a₀ N q z) ^ 2 * z 2 +
          2 * weylC4 a₀ N q z * weylS4 a₀ N q z * pderiv4 2 (weylU4 N q) z * (z 2) ^ 3 -
          2 * weylC4 a₀ N q z * weylS4 a₀ N q z * pderiv4 2 (weylU4 N q) z * z 2 -
          2 * weylC4 a₀ N q z * weylS4 a₀ N q z * (z 1 * pderiv4 1 (weylU4 N q) z) * (z 2) ^ 2 +
          2 * weylC4 a₀ N q z * weylS4 a₀ N q z * (z 1 * pderiv4 1 (weylU4 N q) z) -
          weylC4 a₀ N q z * weylS4 a₀ N q z -
          2 * pderiv4 2 (weylU4 N q) z * (weylX4 a₀ N q z) ^ 2 * (z 2) ^ 2 +
          2 * pderiv4 2 (weylU4 N q) z * (weylX4 a₀ N q z) ^ 2 -
          2 * pderiv4 2 (weylU4 N q) z * weylX4 a₀ N q z * a₀ * (z 2) ^ 2 +
          2 * pderiv4 2 (weylU4 N q) z * weylX4 a₀ N q z * a₀ +
          2 * (weylX4 a₀ N q z) ^ 2 * (z 1 * pderiv4 1 (weylU4 N q) z) * z 2 +
          2 * weylX4 a₀ N q z * a₀ * (z 1 * pderiv4 1 (weylU4 N q) z) * z 2) * hCS
    linear_combination weylEU2_4 N q z * hnum
  · rw [hpsi_fn, pderiv4_div (hdEU.fun_mul hdJ) hdB hBh 2, pderiv4_mul hdEU hdJ 2, hEU2]
    field_simp [hBh]
    have hnum :
        (2 * pderiv4 2 (weylU4 N q) z * weylJ4 a₀ N q z + pderiv4 2 (weylJ4 a₀ N q) z) *
            weylB4 a₀ N q z -
          weylJ4 a₀ N q z * pderiv4 2 (weylB4 a₀ N q) z =
        (-2 * weylC4 a₀ N q z) *
          (2 * z 1 * pderiv4 1 (weylU4 N q) z * weylX4 a₀ N q z + a₀) *
          ((weylX4 a₀ N q z + a₀) ^ 2 - (-(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z)) ^ 2) -
        2 * (pderiv4 2 (weylU4 N q) z *
            ((weylX4 a₀ N q z) ^ 2 + (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2) -
          weylC4 a₀ N q z * weylS4 a₀ N q z) *
          (2 * (weylX4 a₀ N q z + a₀) * (-(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z))) := by
      rw [hDyJ, hDyB, hJ_eq, hB_eq, ← hWy0, ← hWy1]; ring
    linear_combination weylEU2_4 N q z * hnum

/-! ### 6. Verification of `wpQuad12 = 0`, `wpQuadDiff = 0`, `wpQuadSum = 0`, and `wpErnstF = 0` -/

lemma weylB2_sq_sum (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    (weylB2re4 a₀ N q z) ^ 2 + (weylB2im4 a₀ N q z) ^ 2 = (weylB4 a₀ N q z) ^ 2 := by
  have hB : weylB4 a₀ N q z =
      (weylX4 a₀ N q z + a₀) ^ 2 + (z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) ^ 2 :=
    distortedExtremalKerrB_eq_Bh a₀ N q (z 1) (z 2)
  rw [hB]; unfold weylB2re4 weylB2im4 weylB1_4 weylB2_4; ring

lemma weylM4_first_derivs (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    let r := z 1
    let y := z 2
    let Ur := pderiv4 1 (weylU4 N q) z
    let Uy := pderiv4 2 (weylU4 N q) z
    let rPhir := y * r * Ur + (1 - y ^ 2) * Uy
    let Phiy := -(r * Ur) + y * Uy
    let X := weylX4 a₀ N q z
    let C := weylC4 a₀ N q z
    let S := weylS4 a₀ N q z
    let Ah := weylA4 a₀ N q z
    let rDrAh := 2 * X * (X - 2 * a₀ * (1 - y ^ 2) * Phiy) -
      2 * (1 - y ^ 2) * C * (2 * S * rPhir)
    let DyAh := 2 * X * (2 * a₀ * rPhir) + 2 * y * C ^ 2 -
      2 * (1 - y ^ 2) * C * (2 * S * Phiy)
    let rVr := (r * Ur) ^ 2 - rPhir ^ 2
    let Vy := y * (r * Ur) ^ 2 + 2 * (1 - y ^ 2) * r * Ur * Uy - y * (1 - y ^ 2) * Uy ^ 2
    (r * pderiv4 1 (weylM4 a₀ N q) z = (2 * rVr * Ah + rDrAh) * weylEV2_4 N q z) ∧
    (pderiv4 2 (weylM4 a₀ N q) z = (2 * Vy * Ah + DyAh) * weylEV2_4 N q z) := by
  rcases weylPotentials4_pdes N q z with ⟨hPhir, _, _, _, hVr, hVy, _⟩
  rcases pderiv4_weylABJCt a₀ N q z with ⟨hrDrA, hDyA, _, _, _, _, _, _⟩
  dsimp only at hPhir hVr hVy hrDrA hDyA
  have hdA := (contDiff_weylA4 a₀ N q).differentiable (by simp) z
  have hdEV := (contDiff_weylEV2_4 N q).differentiable (by simp) z
  have hEV1 := (pderiv4_weylEU2_EV2 N q z 1).2
  have hEV2 := (pderiv4_weylEU2_EV2 N q z 2).2
  dsimp only
  refine ⟨?_, ?_⟩
  · change z 1 * pderiv4 1 (fun w' => weylA4 a₀ N q w' * weylEV2_4 N q w') z = _
    rw [pderiv4_mul hdA hdEV 1, hEV1]
    have hVr' : z 1 * pderiv4 1 (weylV4 N q) z =
        (z 1 * pderiv4 1 (weylU4 N q) z) ^ 2 -
        (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
          (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z) ^ 2 := by
      rw [hVr, hPhir]
    linear_combination weylEV2_4 N q z * hrDrA + 2 * weylA4 a₀ N q z * weylEV2_4 N q z * hVr'
  · change pderiv4 2 (fun w' => weylA4 a₀ N q w' * weylEV2_4 N q w') z = _
    rw [pderiv4_mul hdA hdEV 2, hEV2, hDyA, hVy]; ring

lemma complex_norm_sq_pair (a b c d x y B : ℝ) (hB : x ^ 2 + y ^ 2 = B ^ 2) :
    ((a * x + b * y) * (c * x + d * y) + (b * x - a * y) * (d * x - c * y) =
      (a * c + b * d) * B ^ 2) ∧
    ((a * x + b * y) ^ 2 + (b * x - a * y) ^ 2 = (a ^ 2 + b ^ 2) * B ^ 2) := by
  rw [← hB]; constructor <;> ring

lemma complex_diff_sq_pair (wr0 wr1 wy0 wy1 Y b1 b2 : ℝ) :
    let B2re := b1 ^ 2 - b2 ^ 2
    let B2im := 2 * b1 * b2
    let B3re := b1 ^ 3 - 3 * b1 * b2 ^ 2
    let B3im := 3 * b1 ^ 2 * b2 - b2 ^ 3
    let sq0 := (wr0 ^ 2 - wr1 ^ 2) + Y * (wy0 ^ 2 - wy1 ^ 2)
    let sq1 := 2 * wr0 * wr1 + Y * (2 * wy0 * wy1)
    ((wr0 * B2re + wr1 * B2im) ^ 2 - (wr1 * B2re - wr0 * B2im) ^ 2) +
      Y * ((wy0 * B2re + wy1 * B2im) ^ 2 - (wy1 * B2re - wy0 * B2im) ^ 2) =
    (b1 * sq0 + b2 * sq1) * B3re + (b1 * sq1 - b2 * sq0) * B3im := by
  dsimp only; ring

lemma complex_second_deriv_r_num (b1 b2 rDrb1 rDrb2 Wr0 Wr1 rDrWr0 rDrWr1 rUr : ℝ) :
    let Bh := b1 ^ 2 + b2 ^ 2
    let B2re := b1 ^ 2 - b2 ^ 2
    let B2im := 2 * b1 * b2
    let B3re := b1 ^ 3 - 3 * b1 * b2 ^ 2
    let B3im := 3 * b1 ^ 2 * b2 - b2 ^ 3
    let rDrB2re := 2 * b1 * rDrb1 - 2 * b2 * rDrb2
    let rDrB2im := 2 * rDrb1 * b2 + 2 * b1 * rDrb2
    let rDrBh := 2 * b1 * rDrb1 + 2 * b2 * rDrb2
    let tr0 := ((1 + 2 * rUr) * Wr0 + rDrWr0) * b1 -
      ((1 + 2 * rUr) * Wr1 + rDrWr1) * b2 - 2 * (Wr0 * rDrb1 - Wr1 * rDrb2)
    let tr1 := ((1 + 2 * rUr) * Wr0 + rDrWr0) * b2 +
      ((1 + 2 * rUr) * Wr1 + rDrWr1) * b1 - 2 * (Wr0 * rDrb2 + Wr1 * rDrb1)
    (((1 + 2 * rUr) * (Wr0 * B2re + Wr1 * B2im) +
      (rDrWr0 * B2re + rDrWr1 * B2im) +
      (Wr0 * rDrB2re + Wr1 * rDrB2im)) * Bh -
      2 * (Wr0 * B2re + Wr1 * B2im) * rDrBh) =
    tr0 * B3re + tr1 * B3im := by
  dsimp only; ring

lemma complex_second_deriv_y_num (b1 b2 mDyb1 mDyb2 Wy0 Wy1 mDyWy0 mDyWy1 Uy y : ℝ) :
    let Bh := b1 ^ 2 + b2 ^ 2
    let B2re := b1 ^ 2 - b2 ^ 2
    let B2im := 2 * b1 * b2
    let B3re := b1 ^ 3 - 3 * b1 * b2 ^ 2
    let B3im := 3 * b1 ^ 2 * b2 - b2 ^ 3
    let mDyB2re := 2 * b1 * mDyb1 - 2 * b2 * mDyb2
    let mDyB2im := 2 * mDyb1 * b2 + 2 * b1 * mDyb2
    let mDyBh := 2 * b1 * mDyb1 + 2 * b2 * mDyb2
    let ty0 := ((2 * (1 - y ^ 2) * Uy - 2 * y) * Wy0 + mDyWy0) * b1 -
      ((2 * (1 - y ^ 2) * Uy - 2 * y) * Wy1 + mDyWy1) * b2 -
      2 * (Wy0 * mDyb1 - Wy1 * mDyb2)
    let ty1 := ((2 * (1 - y ^ 2) * Uy - 2 * y) * Wy0 + mDyWy0) * b2 +
      ((2 * (1 - y ^ 2) * Uy - 2 * y) * Wy1 + mDyWy1) * b1 -
      2 * (Wy0 * mDyb2 + Wy1 * mDyb1)
    ((((2 * (1 - y ^ 2) * Uy - 2 * y) * (Wy0 * B2re + Wy1 * B2im) +
      (mDyWy0 * B2re + mDyWy1 * B2im) +
      (Wy0 * mDyB2re + Wy1 * mDyB2im)) * Bh) -
      2 * (Wy0 * B2re + Wy1 * B2im) * mDyBh) =
    ty0 * B3re + ty1 * B3im := by
  dsimp only; ring

theorem wpQuad12_weyl_eq_zero {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {z : Vec4}
    (hz : z ∈ weylRegDomain4 a₀ N q) :
    wpQuad12 (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q) z = 0 := by
  have hBpos := weylB4_pos_of_mem_reg hz
  have hBh : weylB4 a₀ N q z ≠ 0 := ne_of_gt hBpos
  rcases weyl_twist_cauchy_riemann hz with ⟨htw1, htw2⟩
  rcases pderiv4_weylF4_Psi4 hBpos with ⟨hfr, hpsir, hfy, hpsiy⟩
  rcases weylM4_first_derivs a₀ N q z with ⟨hMr, hMy⟩
  dsimp only at hMr hMy
  have hB2 := weylB2_sq_sum a₀ N q z
  have hdot := (complex_norm_sq_pair
    (weylWr0_4 a₀ N q z) (weylWr1_4 a₀ N q z)
    (weylWy0_4 a₀ N q z) (weylWy1_4 a₀ N q z)
    (weylB2re4 a₀ N q z) (weylB2im4 a₀ N q z) (weylB4 a₀ N q z) hB2).1
  have hCS := weylErnst_CS_sq a₀ N q (z 1) (z 2)
  have hid := (ernst_and_quadrature_poly_identities a₀ (z 1) (z 2)
    (weylX4 a₀ N q z) (weylC4 a₀ N q z) (weylS4 a₀ N q z)
    (pderiv4 1 (weylU4 N q) z) (pderiv4 2 (weylU4 N q) z)
    (pderiv4 1 (pderiv4 1 (weylU4 N q)) z)
    (pderiv4 2 (pderiv4 1 (weylU4 N q)) z) hCS).1
  dsimp only at hid
  have hprod_w : (weylF4 a₀ N q z) ^ 4 * pderiv4 1 (weylW4 a₀ N q) z *
      pderiv4 2 (weylW4 a₀ N q) z =
      -(z 1) * (1 - (z 2) ^ 2) *
        (z 1 * pderiv4 1 (weylPsi4 a₀ N q) z) * pderiv4 2 (weylPsi4 a₀ N q) z := by
    calc
      (weylF4 a₀ N q z) ^ 4 * pderiv4 1 (weylW4 a₀ N q) z * pderiv4 2 (weylW4 a₀ N q) z
        = ((weylF4 a₀ N q z) ^ 2 * pderiv4 1 (weylW4 a₀ N q) z) *
            ((weylF4 a₀ N q z) ^ 2 * pderiv4 2 (weylW4 a₀ N q) z) := by ring
      _ = ((1 - (z 2) ^ 2) * pderiv4 2 (weylPsi4 a₀ N q) z) *
            (-(z 1) ^ 2 * pderiv4 1 (weylPsi4 a₀ N q) z) := by rw [htw1, htw2]
      _ = _ := by ring
  have hcombine :
      (-(z 1) ^ 2 * (1 - (z 2) ^ 2)) * weylM4 a₀ N q z *
          pderiv4 1 (weylF4 a₀ N q) z * pderiv4 2 (weylF4 a₀ N q) z +
        weylM4 a₀ N q z * (weylF4 a₀ N q z) ^ 4 *
          pderiv4 1 (weylW4 a₀ N q) z * pderiv4 2 (weylW4 a₀ N q) z =
      -(z 1) * (1 - (z 2) ^ 2) * weylM4 a₀ N q z * (weylEU2_4 N q z) ^ 2 *
        (weylWr0_4 a₀ N q z * weylWy0_4 a₀ N q z +
          weylWr1_4 a₀ N q z * weylWy1_4 a₀ N q z) / (weylB4 a₀ N q z) ^ 2 := by
    have h1 : (-(z 1) ^ 2 * (1 - (z 2) ^ 2)) * weylM4 a₀ N q z *
        pderiv4 1 (weylF4 a₀ N q) z * pderiv4 2 (weylF4 a₀ N q) z =
        -(z 1) * (1 - (z 2) ^ 2) * weylM4 a₀ N q z *
          ((z 1 * pderiv4 1 (weylF4 a₀ N q) z) * pderiv4 2 (weylF4 a₀ N q) z) := by ring
    have h2 : weylM4 a₀ N q z * (weylF4 a₀ N q z) ^ 4 *
        pderiv4 1 (weylW4 a₀ N q) z * pderiv4 2 (weylW4 a₀ N q) z =
        weylM4 a₀ N q z * ((weylF4 a₀ N q z) ^ 4 *
          pderiv4 1 (weylW4 a₀ N q) z * pderiv4 2 (weylW4 a₀ N q) z) := by ring
    rw [h1, h2, hprod_w, hfr, hpsir, hfy, hpsiy]
    field_simp [hBh]
    linear_combination
      -(z 1) * (1 - (z 2) ^ 2) * weylM4 a₀ N q z * (weylEU2_4 N q z) ^ 2 * hdot
  have hMr_term : (z 1) ^ 2 * z 2 * (weylF4 a₀ N q z) ^ 2 * pderiv4 1 (weylM4 a₀ N q) z =
      z 1 * z 2 * (weylF4 a₀ N q z) ^ 2 * (z 1 * pderiv4 1 (weylM4 a₀ N q) z) := by ring
  unfold wpQuad12
  rw [hcombine, hMr_term, hMr, hMy]
  unfold weylF4 weylM4
  field_simp [hBh]
  have hA_def : weylA4 a₀ N q z =
      (weylX4 a₀ N q z) ^ 2 - (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2 := rfl
  rw [hA_def]
  unfold weylWr0_4 weylWr1_4 weylWy0_4 weylWy1_4 weylAp4
  linear_combination
    z 1 * ((weylX4 a₀ N q z) ^ 2 - (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2) *
      weylEV2_4 N q z * (weylEU2_4 N q z) ^ 2 * hid

theorem wpQuadDiff_weyl_eq_zero {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {z : Vec4}
    (hz : z ∈ weylRegDomain4 a₀ N q) :
    wpQuadDiff (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q) z = 0 := by
  have hBpos := weylB4_pos_of_mem_reg hz
  have hBh : weylB4 a₀ N q z ≠ 0 := ne_of_gt hBpos
  rcases weyl_twist_cauchy_riemann hz with ⟨htw1, htw2⟩
  rcases pderiv4_weylF4_Psi4 hBpos with ⟨hfr, hpsir, hfy, hpsiy⟩
  rcases weylM4_first_derivs a₀ N q z with ⟨hMr, hMy⟩
  dsimp only at hMr hMy
  have hB2 := weylB2_sq_sum a₀ N q z
  have hsq_r := (complex_norm_sq_pair
    (weylWr0_4 a₀ N q z) (weylWr1_4 a₀ N q z)
    (weylWr0_4 a₀ N q z) (weylWr1_4 a₀ N q z)
    (weylB2re4 a₀ N q z) (weylB2im4 a₀ N q z) (weylB4 a₀ N q z) hB2).2
  have hsq_y := (complex_norm_sq_pair
    (weylWy0_4 a₀ N q z) (weylWy1_4 a₀ N q z)
    (weylWy0_4 a₀ N q z) (weylWy1_4 a₀ N q z)
    (weylB2re4 a₀ N q z) (weylB2im4 a₀ N q z) (weylB4 a₀ N q z) hB2).2
  have hCS := weylErnst_CS_sq a₀ N q (z 1) (z 2)
  have hid := (ernst_and_quadrature_poly_identities a₀ (z 1) (z 2)
    (weylX4 a₀ N q z) (weylC4 a₀ N q z) (weylS4 a₀ N q z)
    (pderiv4 1 (weylU4 N q) z) (pderiv4 2 (weylU4 N q) z)
    (pderiv4 1 (pderiv4 1 (weylU4 N q)) z)
    (pderiv4 2 (pderiv4 1 (weylU4 N q)) z) hCS).2.1
  dsimp only at hid
  have hquad_fw :
      (z 1) ^ 4 * (1 - (z 2) ^ 2) * (pderiv4 1 (weylF4 a₀ N q) z) ^ 2 -
        (z 1) ^ 2 * (1 - (z 2) ^ 2) ^ 2 * (pderiv4 2 (weylF4 a₀ N q) z) ^ 2 -
        (z 1) ^ 2 * (weylF4 a₀ N q z) ^ 4 * (pderiv4 1 (weylW4 a₀ N q) z) ^ 2 +
        (1 - (z 2) ^ 2) * (weylF4 a₀ N q z) ^ 4 * (pderiv4 2 (weylW4 a₀ N q) z) ^ 2 =
      (z 1) ^ 2 * (1 - (z 2) ^ 2) * (weylEU2_4 N q z) ^ 2 *
        (((weylWr0_4 a₀ N q z) ^ 2 + (weylWr1_4 a₀ N q z) ^ 2) -
          (1 - (z 2) ^ 2) * ((weylWy0_4 a₀ N q z) ^ 2 + (weylWy1_4 a₀ N q z) ^ 2)) /
        (weylB4 a₀ N q z) ^ 2 := by
    have hw1 : (z 1) ^ 2 * (weylF4 a₀ N q z) ^ 4 * (pderiv4 1 (weylW4 a₀ N q) z) ^ 2 =
        (z 1) ^ 2 * (1 - (z 2) ^ 2) ^ 2 * (pderiv4 2 (weylPsi4 a₀ N q) z) ^ 2 := by
      calc
        (z 1) ^ 2 * (weylF4 a₀ N q z) ^ 4 * (pderiv4 1 (weylW4 a₀ N q) z) ^ 2
          = (z 1) ^ 2 * ((weylF4 a₀ N q z) ^ 2 * pderiv4 1 (weylW4 a₀ N q) z) ^ 2 := by ring
        _ = _ := by rw [htw1]; ring
    have hw2 : (1 - (z 2) ^ 2) * (weylF4 a₀ N q z) ^ 4 * (pderiv4 2 (weylW4 a₀ N q) z) ^ 2 =
        (z 1) ^ 2 * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 (weylPsi4 a₀ N q) z) ^ 2 := by
      calc
        (1 - (z 2) ^ 2) * (weylF4 a₀ N q z) ^ 4 * (pderiv4 2 (weylW4 a₀ N q) z) ^ 2
          = (1 - (z 2) ^ 2) * ((weylF4 a₀ N q z) ^ 2 * pderiv4 2 (weylW4 a₀ N q) z) ^ 2 := by ring
        _ = _ := by rw [htw2]; ring
    have hf1 : (z 1) ^ 4 * (1 - (z 2) ^ 2) * (pderiv4 1 (weylF4 a₀ N q) z) ^ 2 =
        (z 1) ^ 2 * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 (weylF4 a₀ N q) z) ^ 2 := by ring
    rw [hf1, hw1, hw2, hfr, hpsir, hfy, hpsiy]
    field_simp [hBh]
    linear_combination
      (z 1) ^ 2 * (1 - (z 2) ^ 2) * (weylEU2_4 N q z) ^ 2 * hsq_r -
      (z 1) ^ 2 * (1 - (z 2) ^ 2) ^ 2 * (weylEU2_4 N q z) ^ 2 * hsq_y
  unfold wpQuadDiff
  rw [hquad_fw, hMr, hMy]
  unfold weylF4 weylM4
  field_simp [hBh]
  have hA_def : weylA4 a₀ N q z =
      (weylX4 a₀ N q z) ^ 2 - (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2 := rfl
  rw [hA_def]
  unfold weylWr0_4 weylWr1_4 weylWy0_4 weylWy1_4 weylAp4
  linear_combination
    (z 1) ^ 2 * (1 - (z 2) ^ 2) *
      ((weylX4 a₀ N q z) ^ 2 - (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2) *
      weylEV2_4 N q z * (weylEU2_4 N q z) ^ 2 * hid

/-! ### 7. Second-order polynomial derivatives for `wpQuadSum = 0` and `wpErnstF = 0` -/

def weylRPhir4 (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  z 2 * z 1 * pderiv4 1 (weylU4 N q) z + (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z

def weylPhiy4 (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  -(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z

def weylRVr4 (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  (z 1 * pderiv4 1 (weylU4 N q) z) ^ 2 - (weylRPhir4 N q z) ^ 2

def weylVy4 (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  z 2 * (z 1 * pderiv4 1 (weylU4 N q) z) ^ 2 +
    2 * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 (weylU4 N q) z) * pderiv4 2 (weylU4 N q) z -
    z 2 * (1 - (z 2) ^ 2) * (pderiv4 2 (weylU4 N q) z) ^ 2

def weylRDrA4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  2 * weylX4 a₀ N q z * (weylX4 a₀ N q z - 2 * a₀ * (1 - (z 2) ^ 2) * weylPhiy4 N q z) -
    2 * (1 - (z 2) ^ 2) * weylC4 a₀ N q z * (2 * weylS4 a₀ N q z * weylRPhir4 N q z)

def weylDyA4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  2 * weylX4 a₀ N q z * (2 * a₀ * weylRPhir4 N q z) + 2 * z 2 * (weylC4 a₀ N q z) ^ 2 -
    2 * (1 - (z 2) ^ 2) * weylC4 a₀ N q z * (2 * weylS4 a₀ N q z * weylPhiy4 N q z)

def weylMrPoly4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  2 * weylRVr4 N q z * weylA4 a₀ N q z + weylRDrA4 a₀ N q z

def weylMyPoly4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℝ :=
  2 * weylVy4 N q z * weylA4 a₀ N q z + weylDyA4 a₀ N q z

lemma contDiff_weylRPhir_Phiy (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weylRPhir4 N q) ∧ ContDiff ℝ (⊤ : ℕ∞) (weylPhiy4 N q) := by
  have hUr := contDiff_pderiv4_global 1 (contDiff_weylU4 N q)
  have hUy := contDiff_pderiv4_global 2 (contDiff_weylU4 N q)
  refine ⟨(((contDiff_coord4 2).mul (contDiff_coord4 1)).mul hUr).add
      ((contDiff_const.sub ((contDiff_coord4 2).pow 2)).mul hUy),
    (((contDiff_coord4 1).mul hUr).neg).add ((contDiff_coord4 2).mul hUy)⟩

lemma pderiv4_weylRPhir_Phiy (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    let r := z 1
    let y := z 2
    let Ur := pderiv4 1 (weylU4 N q) z
    let Uy := pderiv4 2 (weylU4 N q) z
    let Urr := pderiv4 1 (pderiv4 1 (weylU4 N q)) z
    let Ury := pderiv4 2 (pderiv4 1 (weylU4 N q)) z
    let mUyy := -(r ^ 2 * Urr + 2 * r * Ur) + 2 * y * Uy
    (r * pderiv4 1 (weylRPhir4 N q) z = y * (r * Ur + r ^ 2 * Urr) + (1 - y ^ 2) * (r * Ury)) ∧
    (r * pderiv4 1 (weylPhiy4 N q) z = -(r * Ur + r ^ 2 * Urr) + y * (r * Ury)) ∧
    ((1 - y ^ 2) * pderiv4 2 (weylRPhir4 N q) z =
      (1 - y ^ 2) * (r * Ur + y * r * Ury - 2 * y * Uy) + (1 - y ^ 2) * mUyy) ∧
    (pderiv4 2 (weylPhiy4 N q) z = -(r * Ury) + Uy + y * pderiv4 2 (pderiv4 2 (weylU4 N q)) z) := by
  have hdUr := (contDiff_pderiv4_global 1 (contDiff_weylU4 N q)).differentiable (by simp) z
  have hdUy := (contDiff_pderiv4_global 2 (contDiff_weylU4 N q)).differentiable (by simp) z
  have hdr := differentiableAt_coord4 1 z
  have hdy := differentiableAt_coord4 2 z
  have h1my2 : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
    (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
  have hcomm := (weylU4_pderivs N q z).2.2.2.2
  have hlap := (weylPotentials4_pdes N q z).2.2.2.2.2.2
  dsimp only at hlap ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold weylRPhir4
    rw [pderiv4_add ((hdy.fun_mul hdr).fun_mul hdUr) (h1my2.fun_mul hdUy) 1,
      pderiv4_mul (hdy.fun_mul hdr) hdUr 1, pderiv4_mul hdy hdr 1,
      pderiv4_mul h1my2 hdUy 1,
      pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 1, pderiv4_const,
      pderiv4_sq hdy 1, pderiv4_coord 1 1 z, pderiv4_coord 1 2 z, ← hcomm]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]; ring
  · unfold weylPhiy4
    rw [pderiv4_add (hdr.fun_mul hdUr).fun_neg (hdy.fun_mul hdUy) 1,
      pderiv4_neg 1, pderiv4_mul hdr hdUr 1, pderiv4_mul hdy hdUy 1,
      pderiv4_coord 1 1 z, pderiv4_coord 1 2 z, ← hcomm]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]; ring
  · unfold weylRPhir4
    rw [pderiv4_add ((hdy.fun_mul hdr).fun_mul hdUr) (h1my2.fun_mul hdUy) 2,
      pderiv4_mul (hdy.fun_mul hdr) hdUr 2, pderiv4_mul hdy hdr 2,
      pderiv4_mul h1my2 hdUy 2,
      pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, pderiv4_coord 2 1 z, pderiv4_coord 2 2 z]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    linear_combination (1 - (z 2) ^ 2) * hlap
  · unfold weylPhiy4
    rw [pderiv4_add (hdr.fun_mul hdUr).fun_neg (hdy.fun_mul hdUy) 2,
      pderiv4_neg 2, pderiv4_mul hdr hdUr 2, pderiv4_mul hdy hdUy 2,
      pderiv4_coord 2 1 z, pderiv4_coord 2 2 z]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]; ring

lemma pderiv4_weylMrPoly_MyPoly (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    let r := z 1
    let y := z 2
    let Ur := pderiv4 1 (weylU4 N q) z
    let Uy := pderiv4 2 (weylU4 N q) z
    let Urr := pderiv4 1 (pderiv4 1 (weylU4 N q)) z
    let Ury := pderiv4 2 (pderiv4 1 (weylU4 N q)) z
    let X := weylX4 a₀ N q z
    let C := weylC4 a₀ N q z
    let S := weylS4 a₀ N q z
    let rPhir := y * r * Ur + (1 - y ^ 2) * Uy
    let Phiy := -(r * Ur) + y * Uy
    let rXr := X - 2 * a₀ * (1 - y ^ 2) * Phiy
    let Xy := 2 * a₀ * rPhir
    let rCr := 2 * S * rPhir
    let Cy := 2 * S * Phiy
    let rSr := 2 * C * rPhir
    let Sy := 2 * C * Phiy
    let Ah := weylA4 a₀ N q z
    let rDrAh := 2 * X * rXr - 2 * (1 - y ^ 2) * C * rCr
    let DyAh := 2 * X * Xy + 2 * y * C ^ 2 - 2 * (1 - y ^ 2) * C * Cy
    let mDyAh := (1 - y ^ 2) * DyAh
    let mUyy := -(r ^ 2 * Urr + 2 * r * Ur) + 2 * y * Uy
    let rVr := (r * Ur) ^ 2 - rPhir ^ 2
    let Vy := y * (r * Ur) ^ 2 + 2 * (1 - y ^ 2) * r * Ur * Uy - y * (1 - y ^ 2) * Uy ^ 2
    let rDr_rVr := 2 * (r * Ur) * (r * Ur + r ^ 2 * Urr) -
      2 * rPhir * (y * (r * Ur + r ^ 2 * Urr) + (1 - y ^ 2) * (r * Ury))
    let rDr_rDrAh_true := 2 * rXr ^ 2 +
      2 * X * (rXr - 2 * a₀ * (1 - y ^ 2) * (-(r * Ur + r ^ 2 * Urr) + y * (r * Ury))) -
      2 * (1 - y ^ 2) * (rCr ^ 2 +
        C * (2 * rSr * rPhir + 2 * S * (y * (r * Ur + r ^ 2 * Urr) + (1 - y ^ 2) * (r * Ury))))
    let mDy_Vy := (1 - y ^ 2) * (r * Ur) ^ 2 + 2 * y * (r * Ur) * (r * (1 - y ^ 2) * Ury) -
      4 * y * (1 - y ^ 2) * r * Ur * Uy + 2 * (1 - y ^ 2) ^ 2 * (r * Ury * Uy) +
      2 * (1 - y ^ 2) * r * Ur * mUyy - (1 - 3 * y ^ 2) * (1 - y ^ 2) * Uy ^ 2 -
      2 * y * (1 - y ^ 2) * Uy * mUyy
    let mDy_DyAh := (1 - y ^ 2) * (2 * Xy ^ 2 +
      2 * X * (2 * a₀ * (r * Ur + y * r * Ury - 2 * y * Uy)) +
      2 * C ^ 2 + 4 * y * C * Cy -
      2 * (-2 * y * C * Cy + (1 - y ^ 2) * (Cy ^ 2 +
        C * (2 * Sy * Phiy + 2 * S * (-(r * Ury) + Uy))))) +
      2 * X * (2 * a₀ * (1 - y ^ 2) * mUyy) - 2 * (1 - y ^ 2) * C * (2 * S * y * mUyy)
    (r * pderiv4 1 (weylMrPoly4 a₀ N q) z =
      2 * rDr_rVr * Ah + 2 * rVr * rDrAh + rDr_rDrAh_true) ∧
    ((1 - y ^ 2) * pderiv4 2 (weylMyPoly4 a₀ N q) z =
      2 * mDy_Vy * Ah + 2 * Vy * mDyAh + mDy_DyAh) := by
  rcases pderiv4_weylRPhir_Phiy N q z with ⟨hrRPhir, hrPhiy, hmRPhir, hDyPhiy⟩
  rcases pderiv4_weylXCS a₀ N q z with ⟨hrXr, hXy, _, hrCr, hCy, _, hrSr, hSy⟩
  rcases pderiv4_weylABJCt a₀ N q z with ⟨hrDrA, hDyA, _, _, _, _, _, _⟩
  rcases contDiff_weylRPhir_Phiy N q with ⟨hcdRPhir, hcdPhiy⟩
  have hlap := (weylPotentials4_pdes N q z).2.2.2.2.2.2
  dsimp only at hrRPhir hrPhiy hmRPhir hDyPhiy hrXr hXy hrCr hCy hrSr hSy hrDrA hDyA hlap ⊢
  have hdUr := (contDiff_pderiv4_global 1 (contDiff_weylU4 N q)).differentiable (by simp) z
  have hdUy := (contDiff_pderiv4_global 2 (contDiff_weylU4 N q)).differentiable (by simp) z
  have hdr := differentiableAt_coord4 1 z
  have hdy := differentiableAt_coord4 2 z
  have h1my2 : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
    (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
  have hdRPhir := hcdRPhir.differentiable (by simp) z
  have hdPhiy := hcdPhiy.differentiable (by simp) z
  have hdX := (contDiff_weylX4 a₀ N q).differentiable (by simp) z
  have hdC := (contDiff_weylC4 a₀ N q).differentiable (by simp) z
  have hdS := (contDiff_weylS4 a₀ N q).differentiable (by simp) z
  have hdA := (contDiff_weylA4 a₀ N q).differentiable (by simp) z
  have hdrUr : DifferentiableAt ℝ (fun w' : Vec4 => w' 1 * pderiv4 1 (weylU4 N q) w') z :=
    hdr.fun_mul hdUr
  have hdRVr : DifferentiableAt ℝ (weylRVr4 N q) z :=
    (hdrUr.fun_pow 2).fun_sub (hdRPhir.fun_pow 2)
  have hdVy : DifferentiableAt ℝ (weylVy4 N q) z :=
    ((hdy.fun_mul (hdrUr.fun_pow 2)).fun_add
      (((h1my2.const_mul 2).fun_mul hdrUr).fun_mul hdUy)).fun_sub
      ((hdy.fun_mul h1my2).fun_mul (hdUy.fun_pow 2))
  have hdRDrA : DifferentiableAt ℝ (weylRDrA4 a₀ N q) z :=
    ((hdX.const_mul 2).fun_mul (hdX.fun_sub ((h1my2.const_mul (2 * a₀)).fun_mul hdPhiy))).fun_sub
      (((h1my2.const_mul 2).fun_mul hdC).fun_mul ((hdS.const_mul 2).fun_mul hdRPhir))
  have hdDyA : DifferentiableAt ℝ (weylDyA4 a₀ N q) z :=
    (((hdX.const_mul 2).fun_mul (hdRPhir.const_mul (2 * a₀))).fun_add
      ((hdy.const_mul 2).fun_mul (hdC.fun_pow 2))).fun_sub
      (((h1my2.const_mul 2).fun_mul hdC).fun_mul ((hdS.const_mul 2).fun_mul hdPhiy))
  have hr_rUr : z 1 * pderiv4 1 (fun w' : Vec4 => w' 1 * pderiv4 1 (weylU4 N q) w') z =
      z 1 * pderiv4 1 (weylU4 N q) z + (z 1) ^ 2 * pderiv4 1 (pderiv4 1 (weylU4 N q)) z := by
    rw [pderiv4_mul hdr hdUr 1, pderiv4_coord 1 1 z]; simp; ring
  have hy_rUr : pderiv4 2 (fun w' : Vec4 => w' 1 * pderiv4 1 (weylU4 N q) w') z =
      z 1 * pderiv4 2 (pderiv4 1 (weylU4 N q)) z := by
    rw [pderiv4_mul hdr hdUr 2, pderiv4_coord 2 1 z]; simp
  have h1my2_1 : pderiv4 1 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = 0 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 1, pderiv4_const,
      pderiv4_sq hdy 1, pderiv4_coord 1 2 z]; simp
  have h1my2_2 : pderiv4 2 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = -2 * z 2 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, pderiv4_coord 2 2 z]; simp
  refine ⟨?_, ?_⟩
  · have h1 : z 1 * pderiv4 1 (weylRVr4 N q) z =
        2 * (z 1 * pderiv4 1 (weylU4 N q) z) *
          (z 1 * pderiv4 1 (weylU4 N q) z + (z 1) ^ 2 * pderiv4 1 (pderiv4 1 (weylU4 N q)) z) -
        2 * weylRPhir4 N q z * (z 1 * pderiv4 1 (weylRPhir4 N q) z) := by
      unfold weylRVr4
      rw [pderiv4_sub (hdrUr.fun_pow 2) (hdRPhir.fun_pow 2) 1,
        pderiv4_sq hdrUr 1, pderiv4_sq hdRPhir 1]
      linear_combination 2 * (z 1 * pderiv4 1 (weylU4 N q) z) * hr_rUr
    have h2 : z 1 * pderiv4 1 (weylRDrA4 a₀ N q) z =
        2 * (z 1 * pderiv4 1 (weylX4 a₀ N q) z) *
          (weylX4 a₀ N q z - 2 * a₀ * (1 - (z 2) ^ 2) * weylPhiy4 N q z) +
        2 * weylX4 a₀ N q z *
          (z 1 * pderiv4 1 (weylX4 a₀ N q) z -
            2 * a₀ * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 (weylPhiy4 N q) z)) -
        2 * (1 - (z 2) ^ 2) *
          ((z 1 * pderiv4 1 (weylC4 a₀ N q) z) * (2 * weylS4 a₀ N q z * weylRPhir4 N q z) +
            weylC4 a₀ N q z * (2 * (z 1 * pderiv4 1 (weylS4 a₀ N q) z) * weylRPhir4 N q z +
              2 * weylS4 a₀ N q z * (z 1 * pderiv4 1 (weylRPhir4 N q) z))) := by
      unfold weylRDrA4
      rw [pderiv4_sub
        ((hdX.const_mul 2).fun_mul (hdX.fun_sub ((h1my2.const_mul (2 * a₀)).fun_mul hdPhiy)))
        (((h1my2.const_mul 2).fun_mul hdC).fun_mul ((hdS.const_mul 2).fun_mul hdRPhir)) 1,
        pderiv4_mul (hdX.const_mul 2) (hdX.fun_sub ((h1my2.const_mul (2 * a₀)).fun_mul hdPhiy)) 1,
        pderiv4_const_mul hdX 2 1,
        pderiv4_sub hdX ((h1my2.const_mul (2 * a₀)).fun_mul hdPhiy) 1,
        pderiv4_mul (h1my2.const_mul (2 * a₀)) hdPhiy 1, pderiv4_const_mul h1my2 (2 * a₀) 1, h1my2_1,
        pderiv4_mul ((h1my2.const_mul 2).fun_mul hdC) ((hdS.const_mul 2).fun_mul hdRPhir) 1,
        pderiv4_mul (h1my2.const_mul 2) hdC 1, pderiv4_const_mul h1my2 2 1, h1my2_1,
        pderiv4_mul (hdS.const_mul 2) hdRPhir 1, pderiv4_const_mul hdS 2 1]
      ring
    unfold weylMrPoly4
    rw [pderiv4_add ((hdRVr.const_mul 2).fun_mul hdA) hdRDrA 1,
      pderiv4_mul (hdRVr.const_mul 2) hdA 1, pderiv4_const_mul hdRVr 2 1]
    have hmul :
        z 1 * ((2 * pderiv4 1 (weylRVr4 N q) z * weylA4 a₀ N q z +
            2 * weylRVr4 N q z * pderiv4 1 (weylA4 a₀ N q) z) +
          pderiv4 1 (weylRDrA4 a₀ N q) z) =
        2 * (z 1 * pderiv4 1 (weylRVr4 N q) z) * weylA4 a₀ N q z +
          2 * weylRVr4 N q z * (z 1 * pderiv4 1 (weylA4 a₀ N q) z) +
          (z 1 * pderiv4 1 (weylRDrA4 a₀ N q) z) := by ring
    rw [hmul, h1, h2, hrRPhir, hrPhiy, hrXr, hrCr, hrSr, hrDrA]
    unfold weylRVr4 weylRPhir4 weylPhiy4; ring
  · have h1 : (1 - (z 2) ^ 2) * pderiv4 2 (weylVy4 N q) z =
        (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 (weylU4 N q) z) ^ 2 +
        2 * z 2 * (z 1 * pderiv4 1 (weylU4 N q) z) *
          (z 1 * (1 - (z 2) ^ 2) * pderiv4 2 (pderiv4 1 (weylU4 N q)) z) -
        4 * z 2 * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 (weylU4 N q) z) *
          pderiv4 2 (weylU4 N q) z +
        2 * (1 - (z 2) ^ 2) ^ 2 *
          (z 1 * pderiv4 2 (pderiv4 1 (weylU4 N q)) z * pderiv4 2 (weylU4 N q) z) +
        2 * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 (weylU4 N q) z) *
          ((1 - (z 2) ^ 2) * pderiv4 2 (pderiv4 2 (weylU4 N q)) z) -
        (1 - 3 * (z 2) ^ 2) * (1 - (z 2) ^ 2) * (pderiv4 2 (weylU4 N q) z) ^ 2 -
        2 * z 2 * (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z *
          ((1 - (z 2) ^ 2) * pderiv4 2 (pderiv4 2 (weylU4 N q)) z) := by
      unfold weylVy4
      rw [pderiv4_sub
        ((hdy.fun_mul (hdrUr.fun_pow 2)).fun_add
          (((h1my2.const_mul 2).fun_mul hdrUr).fun_mul hdUy))
        ((hdy.fun_mul h1my2).fun_mul (hdUy.fun_pow 2)) 2,
        pderiv4_add (hdy.fun_mul (hdrUr.fun_pow 2))
          (((h1my2.const_mul 2).fun_mul hdrUr).fun_mul hdUy) 2,
        pderiv4_mul hdy (hdrUr.fun_pow 2) 2, pderiv4_sq hdrUr 2,
        pderiv4_mul ((h1my2.const_mul 2).fun_mul hdrUr) hdUy 2,
        pderiv4_mul (h1my2.const_mul 2) hdrUr 2, pderiv4_const_mul h1my2 2 2, h1my2_2,
        pderiv4_mul (hdy.fun_mul h1my2) (hdUy.fun_pow 2) 2,
        pderiv4_mul hdy h1my2 2, h1my2_2, pderiv4_sq hdUy 2,
        hy_rUr, pderiv4_coord 2 2 z]
      simp only [↓reduceIte]; ring
    have h2 : (1 - (z 2) ^ 2) * pderiv4 2 (weylDyA4 a₀ N q) z =
        (1 - (z 2) ^ 2) *
          (2 * pderiv4 2 (weylX4 a₀ N q) z * (2 * a₀ * weylRPhir4 N q z) +
           2 * (weylC4 a₀ N q z) ^ 2 +
           4 * z 2 * weylC4 a₀ N q z * pderiv4 2 (weylC4 a₀ N q) z -
           2 * (-2 * z 2 * weylC4 a₀ N q z * (2 * weylS4 a₀ N q z * weylPhiy4 N q z) +
             (1 - (z 2) ^ 2) *
               (pderiv4 2 (weylC4 a₀ N q) z * (2 * weylS4 a₀ N q z * weylPhiy4 N q z) +
                 weylC4 a₀ N q z * (2 * pderiv4 2 (weylS4 a₀ N q) z * weylPhiy4 N q z)))) +
        2 * weylX4 a₀ N q z * (2 * a₀ * ((1 - (z 2) ^ 2) * pderiv4 2 (weylRPhir4 N q) z)) -
        4 * (1 - (z 2) ^ 2) * weylC4 a₀ N q z * weylS4 a₀ N q z *
          ((1 - (z 2) ^ 2) * pderiv4 2 (weylPhiy4 N q) z) := by
      unfold weylDyA4
      rw [pderiv4_sub
        (((hdX.const_mul 2).fun_mul (hdRPhir.const_mul (2 * a₀))).fun_add
          ((hdy.const_mul 2).fun_mul (hdC.fun_pow 2)))
        (((h1my2.const_mul 2).fun_mul hdC).fun_mul ((hdS.const_mul 2).fun_mul hdPhiy)) 2,
        pderiv4_add ((hdX.const_mul 2).fun_mul (hdRPhir.const_mul (2 * a₀)))
          ((hdy.const_mul 2).fun_mul (hdC.fun_pow 2)) 2,
        pderiv4_mul (hdX.const_mul 2) (hdRPhir.const_mul (2 * a₀)) 2,
        pderiv4_const_mul hdX 2 2, pderiv4_const_mul hdRPhir (2 * a₀) 2,
        pderiv4_mul (hdy.const_mul 2) (hdC.fun_pow 2) 2,
        pderiv4_const_mul hdy 2 2, pderiv4_sq hdC 2,
        pderiv4_mul ((h1my2.const_mul 2).fun_mul hdC) ((hdS.const_mul 2).fun_mul hdPhiy) 2,
        pderiv4_mul (h1my2.const_mul 2) hdC 2, pderiv4_const_mul h1my2 2 2, h1my2_2,
        pderiv4_mul (hdS.const_mul 2) hdPhiy 2, pderiv4_const_mul hdS 2 2,
        pderiv4_coord 2 2 z]
      simp only [↓reduceIte]; ring
    unfold weylMyPoly4
    rw [pderiv4_add ((hdVy.const_mul 2).fun_mul hdA) hdDyA 2,
      pderiv4_mul (hdVy.const_mul 2) hdA 2, pderiv4_const_mul hdVy 2 2]
    have hmul :
        (1 - (z 2) ^ 2) *
          ((2 * pderiv4 2 (weylVy4 N q) z * weylA4 a₀ N q z +
            2 * weylVy4 N q z * pderiv4 2 (weylA4 a₀ N q) z) +
           pderiv4 2 (weylDyA4 a₀ N q) z) =
        2 * ((1 - (z 2) ^ 2) * pderiv4 2 (weylVy4 N q) z) * weylA4 a₀ N q z +
          2 * weylVy4 N q z * ((1 - (z 2) ^ 2) * pderiv4 2 (weylA4 a₀ N q) z) +
          ((1 - (z 2) ^ 2) * pderiv4 2 (weylDyA4 a₀ N q) z) := by ring
    have hmPhiy : (1 - (z 2) ^ 2) * pderiv4 2 (weylPhiy4 N q) z =
        (1 - (z 2) ^ 2) * (-(z 1 * pderiv4 2 (pderiv4 1 (weylU4 N q)) z) +
          pderiv4 2 (weylU4 N q) z) +
        z 2 * (-( (z 1) ^ 2 * pderiv4 1 (pderiv4 1 (weylU4 N q)) z +
          2 * z 1 * pderiv4 1 (weylU4 N q) z) + 2 * z 2 * pderiv4 2 (weylU4 N q) z) := by
      rw [hDyPhiy]; linear_combination z 2 * hlap
    rw [hmul, h1, hlap, h2, hmRPhir, hmPhiy, hXy, hCy, hSy, hDyA]
    unfold weylVy4 weylRPhir4 weylPhiy4; ring

theorem wpQuadSum_weyl_eq_zero {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {z : Vec4}
    (hz : z ∈ weylRegDomain4 a₀ N q) :
    wpQuadSum (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q) z = 0 := by
  have hBpos := weylB4_pos_of_mem_reg hz
  have hBh : weylB4 a₀ N q z ≠ 0 := ne_of_gt hBpos
  rcases weyl_twist_cauchy_riemann hz with ⟨htw1, htw2⟩
  rcases pderiv4_weylF4_Psi4 hBpos with ⟨hfr, hpsir, hfy, hpsiy⟩
  rcases pderiv4_weylMrPoly_MyPoly a₀ N q z with ⟨hrDrMr, hmDyMy⟩
  dsimp only at hrDrMr hmDyMy
  have hB2 := weylB2_sq_sum a₀ N q z
  have hsq_r := (complex_norm_sq_pair
    (weylWr0_4 a₀ N q z) (weylWr1_4 a₀ N q z)
    (weylWr0_4 a₀ N q z) (weylWr1_4 a₀ N q z)
    (weylB2re4 a₀ N q z) (weylB2im4 a₀ N q z) (weylB4 a₀ N q z) hB2).2
  have hsq_y := (complex_norm_sq_pair
    (weylWy0_4 a₀ N q z) (weylWy1_4 a₀ N q z)
    (weylWy0_4 a₀ N q z) (weylWy1_4 a₀ N q z)
    (weylB2re4 a₀ N q z) (weylB2im4 a₀ N q z) (weylB4 a₀ N q z) hB2).2
  have hCS := weylErnst_CS_sq a₀ N q (z 1) (z 2)
  have hid := (ernst_and_quadrature_poly_identities a₀ (z 1) (z 2)
    (weylX4 a₀ N q z) (weylC4 a₀ N q z) (weylS4 a₀ N q z)
    (pderiv4 1 (weylU4 N q) z) (pderiv4 2 (weylU4 N q) z)
    (pderiv4 1 (pderiv4 1 (weylU4 N q)) z)
    (pderiv4 2 (pderiv4 1 (weylU4 N q)) z) hCS).2.2.2
  dsimp only at hid
  -- Global first-derivative product formulas for `weylM4`
  have hM_r_fn : (fun w' : Vec4 => w' 1 * pderiv4 1 (weylM4 a₀ N q) w') =
      fun w' => weylMrPoly4 a₀ N q w' * weylEV2_4 N q w' := by
    ext w'; exact (weylM4_first_derivs a₀ N q w').1
  have hM_y_fn : pderiv4 2 (weylM4 a₀ N q) =
      fun w' => weylMyPoly4 a₀ N q w' * weylEV2_4 N q w' := by
    ext w'
    have h2 := (weylM4_first_derivs a₀ N q w').2
    dsimp only at h2
    rw [h2]
    unfold weylMyPoly4 weylVy4 weylDyA4 weylRPhir4 weylPhiy4
    ring
  have hcdM : ContDiff ℝ (⊤ : ℕ∞) (weylM4 a₀ N q) :=
    (contDiff_weylA4 a₀ N q).mul (contDiff_weylEV2_4 N q)
  have hdMr : DifferentiableAt ℝ (pderiv4 1 (weylM4 a₀ N q)) z :=
    (contDiff_pderiv4_global 1 hcdM).differentiable (by simp) z
  have hdEV := (contDiff_weylEV2_4 N q).differentiable (by simp) z
  rcases contDiff_weylRPhir_Phiy N q with ⟨hcdRPhir, hcdPhiy⟩
  have hcdRVr : ContDiff ℝ (⊤ : ℕ∞) (weylRVr4 N q) :=
    (((contDiff_coord4 1).mul (contDiff_pderiv4_global 1 (contDiff_weylU4 N q))).pow 2).sub
      (hcdRPhir.pow 2)
  have hcdVy : ContDiff ℝ (⊤ : ℕ∞) (weylVy4 N q) :=
    (((contDiff_coord4 2).mul
        (((contDiff_coord4 1).mul
          (contDiff_pderiv4_global 1 (contDiff_weylU4 N q))).pow 2)).add
      (((contDiff_const.mul (contDiff_const.sub ((contDiff_coord4 2).pow 2))).mul
          ((contDiff_coord4 1).mul (contDiff_pderiv4_global 1 (contDiff_weylU4 N q)))).mul
        (contDiff_pderiv4_global 2 (contDiff_weylU4 N q)))).sub
      (((contDiff_coord4 2).mul (contDiff_const.sub ((contDiff_coord4 2).pow 2))).mul
        ((contDiff_pderiv4_global 2 (contDiff_weylU4 N q)).pow 2))
  have hcdRDrA : ContDiff ℝ (⊤ : ℕ∞) (weylRDrA4 a₀ N q) :=
    (((contDiff_const.mul (contDiff_weylX4 a₀ N q)).mul
        ((contDiff_weylX4 a₀ N q).sub
          ((contDiff_const.mul (contDiff_const.sub ((contDiff_coord4 2).pow 2))).mul hcdPhiy))).sub
      (((contDiff_const.mul (contDiff_const.sub ((contDiff_coord4 2).pow 2))).mul
          (contDiff_weylC4 a₀ N q)).mul
        ((contDiff_const.mul (contDiff_weylS4 a₀ N q)).mul hcdRPhir)))
  have hcdDyA : ContDiff ℝ (⊤ : ℕ∞) (weylDyA4 a₀ N q) :=
    ((((contDiff_const.mul (contDiff_weylX4 a₀ N q)).mul (contDiff_const.mul hcdRPhir)).add
        ((contDiff_const.mul (contDiff_coord4 2)).mul ((contDiff_weylC4 a₀ N q).pow 2))).sub
      (((contDiff_const.mul (contDiff_const.sub ((contDiff_coord4 2).pow 2))).mul
          (contDiff_weylC4 a₀ N q)).mul
        ((contDiff_const.mul (contDiff_weylS4 a₀ N q)).mul hcdPhiy)))
  have hdMrPoly : DifferentiableAt ℝ (weylMrPoly4 a₀ N q) z :=
    (((contDiff_const.mul hcdRVr).mul (contDiff_weylA4 a₀ N q)).add hcdRDrA).differentiable
      (by simp) z
  have hdMyPoly : DifferentiableAt ℝ (weylMyPoly4 a₀ N q) z :=
    (((contDiff_const.mul hcdVy).mul (contDiff_weylA4 a₀ N q)).add hcdDyA).differentiable
      (by simp) z
  have hEV1 := (pderiv4_weylEU2_EV2 N q z 1).2
  have hEV2 := (pderiv4_weylEU2_EV2 N q z 2).2
  rcases weylPotentials4_pdes N q z with ⟨hPhir, _, _, _, hVr, hVy, _⟩
  dsimp only at hPhir hVr hVy
  have hVr_eq : z 1 * pderiv4 1 (weylV4 N q) z = weylRVr4 N q z := by
    rw [hVr, hPhir]; rfl
  have hVy_eq : pderiv4 2 (weylV4 N q) z = weylVy4 N q z := hVy
  have hM_rad :
      (z 1) ^ 2 * (weylM4 a₀ N q z * pderiv4 1 (pderiv4 1 (weylM4 a₀ N q)) z -
          (pderiv4 1 (weylM4 a₀ N q) z) ^ 2) +
        z 1 * weylM4 a₀ N q z * pderiv4 1 (weylM4 a₀ N q) z =
      (weylEV2_4 N q z) ^ 2 *
        ((z 1 * pderiv4 1 (weylMrPoly4 a₀ N q) z) * weylA4 a₀ N q z -
          weylMrPoly4 a₀ N q z * weylRDrA4 a₀ N q z) := by
    have hprod : pderiv4 1 (fun w' : Vec4 => w' 1 * pderiv4 1 (weylM4 a₀ N q) w') z =
        pderiv4 1 (weylM4 a₀ N q) z + z 1 * pderiv4 1 (pderiv4 1 (weylM4 a₀ N q)) z := by
      rw [pderiv4_mul (differentiableAt_coord4 1 z) hdMr 1, pderiv4_coord 1 1 z]; simp
    have hprod' : pderiv4 1 (fun w' : Vec4 => w' 1 * pderiv4 1 (weylM4 a₀ N q) w') z =
        pderiv4 1 (weylMrPoly4 a₀ N q) z * weylEV2_4 N q z +
          weylMrPoly4 a₀ N q z * (2 * pderiv4 1 (weylV4 N q) z * weylEV2_4 N q z) := by
      rw [hM_r_fn, pderiv4_mul hdMrPoly hdEV 1, hEV1]
    have hrMr := congr_fun hM_r_fn z
    dsimp only at hrMr
    have hkey :
        (z 1) ^ 2 * (weylM4 a₀ N q z * pderiv4 1 (pderiv4 1 (weylM4 a₀ N q)) z -
            (pderiv4 1 (weylM4 a₀ N q) z) ^ 2) +
          z 1 * weylM4 a₀ N q z * pderiv4 1 (weylM4 a₀ N q) z =
        weylM4 a₀ N q z * (z 1 * (pderiv4 1 (weylM4 a₀ N q) z +
            z 1 * pderiv4 1 (pderiv4 1 (weylM4 a₀ N q)) z)) -
          (z 1 * pderiv4 1 (weylM4 a₀ N q) z) ^ 2 := by ring
    rw [hkey, ← hprod, hprod', hrMr]
    have hVr_sub : z 1 * (pderiv4 1 (weylMrPoly4 a₀ N q) z * weylEV2_4 N q z +
        weylMrPoly4 a₀ N q z * (2 * pderiv4 1 (weylV4 N q) z * weylEV2_4 N q z)) =
        ((z 1 * pderiv4 1 (weylMrPoly4 a₀ N q) z) +
          2 * weylRVr4 N q z * weylMrPoly4 a₀ N q z) * weylEV2_4 N q z := by
      rw [← hVr_eq]; ring
    rw [hVr_sub]; unfold weylM4 weylMrPoly4; ring
  have hM_pol :
      (1 - (z 2) ^ 2) * (weylM4 a₀ N q z * pderiv4 2 (pderiv4 2 (weylM4 a₀ N q)) z -
          (pderiv4 2 (weylM4 a₀ N q) z) ^ 2) -
        z 2 * weylM4 a₀ N q z * pderiv4 2 (weylM4 a₀ N q) z =
      (weylEV2_4 N q z) ^ 2 *
        ((((1 - (z 2) ^ 2) * pderiv4 2 (weylMyPoly4 a₀ N q) z -
            z 2 * weylMyPoly4 a₀ N q z) * weylA4 a₀ N q z) -
          weylMyPoly4 a₀ N q z * ((1 - (z 2) ^ 2) * weylDyA4 a₀ N q z)) := by
    have hMy_z := congr_fun hM_y_fn z
    have hMyy : pderiv4 2 (pderiv4 2 (weylM4 a₀ N q)) z =
        (pderiv4 2 (weylMyPoly4 a₀ N q) z + 2 * weylVy4 N q z * weylMyPoly4 a₀ N q z) *
          weylEV2_4 N q z := by
      conv_lhs => rw [hM_y_fn]
      rw [pderiv4_mul hdMyPoly hdEV 2, hEV2, hVy_eq]; ring
    rw [hMyy, hMy_z]; unfold weylM4 weylMyPoly4; ring
  have hquad_fw :
      (z 1) ^ 4 * (1 - (z 2) ^ 2) * (pderiv4 1 (weylF4 a₀ N q) z) ^ 2 +
        (z 1) ^ 2 * (1 - (z 2) ^ 2) ^ 2 * (pderiv4 2 (weylF4 a₀ N q) z) ^ 2 +
        (z 1) ^ 2 * (weylF4 a₀ N q z) ^ 4 * (pderiv4 1 (weylW4 a₀ N q) z) ^ 2 +
        (1 - (z 2) ^ 2) * (weylF4 a₀ N q z) ^ 4 * (pderiv4 2 (weylW4 a₀ N q) z) ^ 2 =
      (z 1) ^ 2 * (1 - (z 2) ^ 2) * (weylEU2_4 N q z) ^ 2 *
        (((weylWr0_4 a₀ N q z) ^ 2 + (weylWr1_4 a₀ N q z) ^ 2) +
          (1 - (z 2) ^ 2) * ((weylWy0_4 a₀ N q z) ^ 2 + (weylWy1_4 a₀ N q z) ^ 2)) /
        (weylB4 a₀ N q z) ^ 2 := by
    have hw1 : (z 1) ^ 2 * (weylF4 a₀ N q z) ^ 4 * (pderiv4 1 (weylW4 a₀ N q) z) ^ 2 =
        (z 1) ^ 2 * (1 - (z 2) ^ 2) ^ 2 * (pderiv4 2 (weylPsi4 a₀ N q) z) ^ 2 := by
      calc
        (z 1) ^ 2 * (weylF4 a₀ N q z) ^ 4 * (pderiv4 1 (weylW4 a₀ N q) z) ^ 2
          = (z 1) ^ 2 * ((weylF4 a₀ N q z) ^ 2 * pderiv4 1 (weylW4 a₀ N q) z) ^ 2 := by ring
        _ = _ := by rw [htw1]; ring
    have hw2 : (1 - (z 2) ^ 2) * (weylF4 a₀ N q z) ^ 4 * (pderiv4 2 (weylW4 a₀ N q) z) ^ 2 =
        (z 1) ^ 2 * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 (weylPsi4 a₀ N q) z) ^ 2 := by
      calc
        (1 - (z 2) ^ 2) * (weylF4 a₀ N q z) ^ 4 * (pderiv4 2 (weylW4 a₀ N q) z) ^ 2
          = (1 - (z 2) ^ 2) * ((weylF4 a₀ N q z) ^ 2 * pderiv4 2 (weylW4 a₀ N q) z) ^ 2 := by ring
        _ = _ := by rw [htw2]; ring
    have hf1 : (z 1) ^ 4 * (1 - (z 2) ^ 2) * (pderiv4 1 (weylF4 a₀ N q) z) ^ 2 =
        (z 1) ^ 2 * (1 - (z 2) ^ 2) * (z 1 * pderiv4 1 (weylF4 a₀ N q) z) ^ 2 := by ring
    rw [hf1, hw1, hw2, hfr, hpsir, hfy, hpsiy]
    field_simp [hBh]
    linear_combination
      (z 1) ^ 2 * (1 - (z 2) ^ 2) * (weylEU2_4 N q z) ^ 2 * hsq_r +
      (z 1) ^ 2 * (1 - (z 2) ^ 2) ^ 2 * (weylEU2_4 N q z) ^ 2 * hsq_y
  unfold wpQuadSum
  have hsplit :
      ((z 1) ^ 2 * (weylM4 a₀ N q z * pderiv4 1 (pderiv4 1 (weylM4 a₀ N q)) z -
          (pderiv4 1 (weylM4 a₀ N q) z) ^ 2) +
        z 1 * weylM4 a₀ N q z * pderiv4 1 (weylM4 a₀ N q) z +
        (1 - (z 2) ^ 2) * (weylM4 a₀ N q z * pderiv4 2 (pderiv4 2 (weylM4 a₀ N q)) z -
          (pderiv4 2 (weylM4 a₀ N q) z) ^ 2) -
        z 2 * weylM4 a₀ N q z * pderiv4 2 (weylM4 a₀ N q) z) =
      ((z 1) ^ 2 * (weylM4 a₀ N q z * pderiv4 1 (pderiv4 1 (weylM4 a₀ N q)) z -
          (pderiv4 1 (weylM4 a₀ N q) z) ^ 2) +
        z 1 * weylM4 a₀ N q z * pderiv4 1 (weylM4 a₀ N q) z) +
      ((1 - (z 2) ^ 2) * (weylM4 a₀ N q z * pderiv4 2 (pderiv4 2 (weylM4 a₀ N q)) z -
          (pderiv4 2 (weylM4 a₀ N q) z) ^ 2) -
        z 2 * weylM4 a₀ N q z * pderiv4 2 (weylM4 a₀ N q) z) := by ring
  rw [hsplit, hM_rad, hM_pol, hquad_fw, hrDrMr, hmDyMy]
  unfold weylF4 weylM4
  field_simp [hBh]
  have hA_def : weylA4 a₀ N q z =
      (weylX4 a₀ N q z) ^ 2 - (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2 := rfl
  rw [← hA_def] at hid
  unfold weylMrPoly4 weylMyPoly4 weylRVr4 weylVy4 weylRDrA4 weylDyA4 weylRPhir4 weylPhiy4
    weylWr0_4 weylWr1_4 weylWy0_4 weylWy1_4 weylAp4
  linear_combination
    (z 1) ^ 2 * (1 - (z 2) ^ 2) * (weylA4 a₀ N q z) ^ 2 *
      (weylEV2_4 N q z) ^ 2 * (weylEU2_4 N q z) ^ 2 * hid

lemma pderiv4_weylWr_Wy_B2 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    let r := z 1
    let y := z 2
    let Ur := pderiv4 1 (weylU4 N q) z
    let Uy := pderiv4 2 (weylU4 N q) z
    let Urr := pderiv4 1 (pderiv4 1 (weylU4 N q)) z
    let Ury := pderiv4 2 (pderiv4 1 (weylU4 N q)) z
    let X := weylX4 a₀ N q z
    let C := weylC4 a₀ N q z
    let S := weylS4 a₀ N q z
    let rPhir := y * r * Ur + (1 - y ^ 2) * Uy
    let Phiy := -(r * Ur) + y * Uy
    let rXr := X - 2 * a₀ * (1 - y ^ 2) * Phiy
    let Xy := 2 * a₀ * rPhir
    let rCr := 2 * S * rPhir
    let Cy := 2 * S * Phiy
    let rSr := 2 * C * rPhir
    let Sy := 2 * C * Phiy
    let Ap := weylAp4 a₀ N q z
    let mUyy := -(r ^ 2 * Urr + 2 * r * Ur) + 2 * y * Uy
    let rDrAp := 2 * X * rXr + 2 * (1 - y ^ 2) * C * rCr
    let mDyAp := (1 - y ^ 2) * (2 * X * Xy - 2 * y * C ^ 2 + 2 * (1 - y ^ 2) * C * Cy)
    let b1 := weylB1_4 a₀ N q z
    let b2 := weylB2_4 a₀ N q z
    let rDrb1 := rXr
    let rDrb2 := -(y * rCr + rSr)
    let mDyb1 := (1 - y ^ 2) * Xy
    let mDyb2 := -(1 - y ^ 2) * (C + y * Cy + Sy)
    (r * pderiv4 1 (weylWr0_4 a₀ N q) z =
      2 * ((Ur + r * Urr) * r * Ap + r * Ur * rDrAp + a₀ * rXr)) ∧
    (r * pderiv4 1 (weylWr1_4 a₀ N q) z =
      2 * rXr * (2 * C * (1 - y ^ 2) * Uy - S) +
        2 * X * (2 * rCr * (1 - y ^ 2) * Uy + 2 * C * (1 - y ^ 2) * (r * Ury) - rSr)) ∧
    ((1 - y ^ 2) * pderiv4 2 (weylWy0_4 a₀ N q) z =
      2 * (mUyy * Ap + Uy * mDyAp - (1 - y ^ 2) * (Cy * S + C * Sy))) ∧
    ((1 - y ^ 2) * pderiv4 2 (weylWy1_4 a₀ N q) z =
      -2 * (1 - y ^ 2) * Cy * (2 * r * Ur * X + a₀) -
        2 * C * (2 * r * (1 - y ^ 2) * Ury * X + 2 * r * Ur * (1 - y ^ 2) * Xy)) ∧
    (r * pderiv4 1 (weylB2re4 a₀ N q) z = 2 * b1 * rDrb1 - 2 * b2 * rDrb2) ∧
    (r * pderiv4 1 (weylB2im4 a₀ N q) z = 2 * rDrb1 * b2 + 2 * b1 * rDrb2) ∧
    ((1 - y ^ 2) * pderiv4 2 (weylB2re4 a₀ N q) z = 2 * b1 * mDyb1 - 2 * b2 * mDyb2) ∧
    ((1 - y ^ 2) * pderiv4 2 (weylB2im4 a₀ N q) z = 2 * mDyb1 * b2 + 2 * b1 * mDyb2) := by
  rcases pderiv4_weylXCS a₀ N q z with ⟨hrXr, hXy, _, hrCr, hCy, _, hrSr, hSy⟩
  have hcomm := (weylU4_pderivs N q z).2.2.2.2
  have hlap := (weylPotentials4_pdes N q z).2.2.2.2.2.2
  dsimp only at hrXr hXy hrCr hCy hrSr hSy hlap ⊢
  have hdUr := (contDiff_pderiv4_global 1 (contDiff_weylU4 N q)).differentiable (by simp) z
  have hdUy := (contDiff_pderiv4_global 2 (contDiff_weylU4 N q)).differentiable (by simp) z
  have hdr := differentiableAt_coord4 1 z
  have hdy := differentiableAt_coord4 2 z
  have h1my2 : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
    (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
  have hdX := (contDiff_weylX4 a₀ N q).differentiable (by simp) z
  have hdC := (contDiff_weylC4 a₀ N q).differentiable (by simp) z
  have hdS := (contDiff_weylS4 a₀ N q).differentiable (by simp) z
  have hdAp := (contDiff_weylAp4 a₀ N q).differentiable (by simp) z
  have hdb1 : DifferentiableAt ℝ (weylB1_4 a₀ N q) z := hdX.add_const a₀
  have hdb2 : DifferentiableAt ℝ (weylB2_4 a₀ N q) z := ((hdy.fun_mul hdC).fun_add hdS).fun_neg
  have h1my2_1 : pderiv4 1 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = 0 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 1, pderiv4_const,
      pderiv4_sq hdy 1, pderiv4_coord 1 2 z]; simp
  have h1my2_2 : pderiv4 2 (fun w' : Vec4 => 1 - (w' 2) ^ 2) z = -2 * z 2 := by
    rw [pderiv4_sub (differentiableAt_const 1) (hdy.fun_pow 2) 2, pderiv4_const,
      pderiv4_sq hdy 2, pderiv4_coord 2 2 z]; simp
  have hrAp : z 1 * pderiv4 1 (weylAp4 a₀ N q) z =
      2 * weylX4 a₀ N q z * (z 1 * pderiv4 1 (weylX4 a₀ N q) z) +
        2 * (1 - (z 2) ^ 2) * weylC4 a₀ N q z * (z 1 * pderiv4 1 (weylC4 a₀ N q) z) := by
    unfold weylAp4
    rw [pderiv4_add (hdX.fun_pow 2) (h1my2.fun_mul (hdC.fun_pow 2)) 1,
      pderiv4_sq hdX 1, pderiv4_mul h1my2 (hdC.fun_pow 2) 1, h1my2_1, pderiv4_sq hdC 1]; ring
  have hyAp : pderiv4 2 (weylAp4 a₀ N q) z =
      2 * weylX4 a₀ N q z * pderiv4 2 (weylX4 a₀ N q) z -
        2 * z 2 * (weylC4 a₀ N q z) ^ 2 +
        2 * (1 - (z 2) ^ 2) * weylC4 a₀ N q z * pderiv4 2 (weylC4 a₀ N q) z := by
    unfold weylAp4
    rw [pderiv4_add (hdX.fun_pow 2) (h1my2.fun_mul (hdC.fun_pow 2)) 2,
      pderiv4_sq hdX 2, pderiv4_mul h1my2 (hdC.fun_pow 2) 2, h1my2_2, pderiv4_sq hdC 2]; ring
  have hrb1 : z 1 * pderiv4 1 (weylB1_4 a₀ N q) z = z 1 * pderiv4 1 (weylX4 a₀ N q) z := by
    unfold weylB1_4; rw [pderiv4_add hdX (differentiableAt_const a₀) 1, pderiv4_const, add_zero]
  have hyb1 : pderiv4 2 (weylB1_4 a₀ N q) z = pderiv4 2 (weylX4 a₀ N q) z := by
    unfold weylB1_4; rw [pderiv4_add hdX (differentiableAt_const a₀) 2, pderiv4_const, add_zero]
  have hrb2 : z 1 * pderiv4 1 (weylB2_4 a₀ N q) z =
      -(z 2 * (z 1 * pderiv4 1 (weylC4 a₀ N q) z) + z 1 * pderiv4 1 (weylS4 a₀ N q) z) := by
    unfold weylB2_4
    rw [pderiv4_neg 1, pderiv4_add (hdy.fun_mul hdC) hdS 1,
      pderiv4_mul hdy hdC 1, pderiv4_coord 1 2 z]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]; ring
  have hyb2 : pderiv4 2 (weylB2_4 a₀ N q) z =
      -(weylC4 a₀ N q z + z 2 * pderiv4 2 (weylC4 a₀ N q) z + pderiv4 2 (weylS4 a₀ N q) z) := by
    unfold weylB2_4
    rw [pderiv4_neg 2, pderiv4_add (hdy.fun_mul hdC) hdS 2,
      pderiv4_mul hdy hdC 2, pderiv4_coord 2 2 z]
    simp only [↓reduceIte]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold weylWr0_4
    rw [pderiv4_const_mul (((hdr.fun_mul hdUr).fun_mul hdAp).fun_add (hdX.const_mul a₀)) 2 1,
      pderiv4_add ((hdr.fun_mul hdUr).fun_mul hdAp) (hdX.const_mul a₀) 1,
      pderiv4_mul (hdr.fun_mul hdUr) hdAp 1, pderiv4_mul hdr hdUr 1,
      pderiv4_const_mul hdX a₀ 1, pderiv4_coord 1 1 z]
    simp only [↓reduceIte]
    linear_combination 2 * pderiv4 1 (weylU4 N q) z * z 1 * hrAp +
      (2 * pderiv4 1 (weylU4 N q) z * z 1 * 2 * weylX4 a₀ N q z + 2 * a₀) * hrXr +
      2 * pderiv4 1 (weylU4 N q) z * z 1 * 2 * (1 - (z 2) ^ 2) * weylC4 a₀ N q z * hrCr
  · unfold weylWr1_4
    have hP : DifferentiableAt ℝ (fun w' =>
        2 * weylC4 a₀ N q w' * (1 - (w' 2) ^ 2) * pderiv4 2 (weylU4 N q) w' -
          weylS4 a₀ N q w') z :=
      (((hdC.const_mul 2).fun_mul h1my2).fun_mul hdUy).fun_sub hdS
    rw [pderiv4_mul (hdX.const_mul 2) hP 1, pderiv4_const_mul hdX 2 1,
      pderiv4_sub (((hdC.const_mul 2).fun_mul h1my2).fun_mul hdUy) hdS 1,
      pderiv4_mul ((hdC.const_mul 2).fun_mul h1my2) hdUy 1,
      pderiv4_mul (hdC.const_mul 2) h1my2 1, pderiv4_const_mul hdC 2 1, h1my2_1, ← hcomm]
    linear_combination
      2 * (2 * weylC4 a₀ N q z * (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z -
        weylS4 a₀ N q z) * hrXr +
      4 * weylX4 a₀ N q z * (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z * hrCr -
      2 * weylX4 a₀ N q z * hrSr
  · unfold weylWy0_4
    rw [pderiv4_const_mul ((hdUy.fun_mul hdAp).fun_sub (hdC.fun_mul hdS)) 2 2,
      pderiv4_sub (hdUy.fun_mul hdAp) (hdC.fun_mul hdS) 2,
      pderiv4_mul hdUy hdAp 2, pderiv4_mul hdC hdS 2, hyAp, hXy, hCy, hSy]
    linear_combination 2 * weylAp4 a₀ N q z * hlap
  · unfold weylWy1_4
    have hP : DifferentiableAt ℝ (fun w' =>
        2 * w' 1 * pderiv4 1 (weylU4 N q) w' * weylX4 a₀ N q w' + a₀) z :=
      (((hdr.const_mul 2).fun_mul hdUr).fun_mul hdX).add_const a₀
    rw [pderiv4_mul (hdC.const_mul (-2)) hP 2, pderiv4_const_mul hdC (-2) 2,
      pderiv4_add (((hdr.const_mul 2).fun_mul hdUr).fun_mul hdX) (differentiableAt_const a₀) 2,
      pderiv4_const,
      pderiv4_mul ((hdr.const_mul 2).fun_mul hdUr) hdX 2,
      pderiv4_mul (hdr.const_mul 2) hdUr 2, pderiv4_const_mul hdr 2 2,
      pderiv4_coord 2 1 z, hXy, hCy]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]; ring
  · unfold weylB2re4
    rw [pderiv4_sub (hdb1.fun_pow 2) (hdb2.fun_pow 2) 1, pderiv4_sq hdb1 1, pderiv4_sq hdb2 1]
    linear_combination 2 * weylB1_4 a₀ N q z * (hrb1.trans hrXr) -
      2 * weylB2_4 a₀ N q z * (hrb2.trans (by rw [hrCr, hrSr]))
  · unfold weylB2im4
    rw [pderiv4_mul (hdb1.const_mul 2) hdb2 1, pderiv4_const_mul hdb1 2 1]
    linear_combination 2 * weylB2_4 a₀ N q z * (hrb1.trans hrXr) +
      2 * weylB1_4 a₀ N q z * (hrb2.trans (by rw [hrCr, hrSr]))
  · unfold weylB2re4
    rw [pderiv4_sub (hdb1.fun_pow 2) (hdb2.fun_pow 2) 2, pderiv4_sq hdb1 2, pderiv4_sq hdb2 2,
      hyb1, hyb2, hXy, hCy, hSy]; ring
  · unfold weylB2im4
    rw [pderiv4_mul (hdb1.const_mul 2) hdb2 2, pderiv4_const_mul hdb1 2 2,
      hyb1, hyb2, hXy, hCy, hSy]; ring

theorem wpErnstF_weyl_eq_zero {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {z : Vec4}
    (hz : z ∈ weylRegDomain4 a₀ N q) :
    wpErnstF (weylF4 a₀ N q) (weylW4 a₀ N q) z = 0 := by
  have hT := isWeylPapapetrouTripleOn_weylRegDomain4 a₀ N q
  have hBpos := weylB4_pos_of_mem_reg hz
  have hBh : weylB4 a₀ N q z ≠ 0 := ne_of_gt hBpos
  have hBh2 : (weylB4 a₀ N q z) ^ 2 ≠ 0 := pow_ne_zero 2 hBh
  rcases weyl_twist_cauchy_riemann hz with ⟨htw1, htw2⟩
  rcases pderiv4_weylF4_Psi4 hBpos with ⟨hfr, hpsir, hfy, hpsiy⟩
  rcases pderiv4_weylWr_Wy_B2 a₀ N q z with
    ⟨hrWr0, hrWr1, hmWy0, hmWy1, hrB2re, hrB2im, hmB2re, hmB2im⟩
  rcases pderiv4_weylABJCt a₀ N q z with ⟨_, _, hrDrB, hDyB, _, _, _, _⟩
  dsimp only at hrWr0 hrWr1 hmWy0 hmWy1 hrB2re hrB2im hmB2re hmB2im hrDrB hDyB
  have hCS := weylErnst_CS_sq a₀ N q (z 1) (z 2)
  have hid_re := (ernst_and_quadrature_poly_identities a₀ (z 1) (z 2)
    (weylX4 a₀ N q z) (weylC4 a₀ N q z) (weylS4 a₀ N q z)
    (pderiv4 1 (weylU4 N q) z) (pderiv4 2 (weylU4 N q) z)
    (pderiv4 1 (pderiv4 1 (weylU4 N q)) z)
    (pderiv4 2 (pderiv4 1 (weylU4 N q)) z) hCS).2.2.1
  have hid_im := ernst_im_Z_eq_zero a₀ (z 1) (z 2)
    (weylX4 a₀ N q z) (weylC4 a₀ N q z) (weylS4 a₀ N q z)
    (pderiv4 1 (weylU4 N q) z) (pderiv4 2 (weylU4 N q) z)
    (pderiv4 1 (pderiv4 1 (weylU4 N q)) z)
    (pderiv4 2 (pderiv4 1 (weylU4 N q)) z) hCS
  dsimp only at hid_re hid_im
  -- Differentiability for second derivatives of `weylF4`
  have hd_fr : DifferentiableAt ℝ (pderiv4 1 (weylF4 a₀ N q)) z :=
    ((contDiffOn_pderiv4_top 1 hT.isOpen_V hT.smooth_f).contDiffAt
      (hT.isOpen_V.mem_nhds hz)).differentiableAt (by simp)
  have hdEU := (contDiff_weylEU2_4 N q).differentiable (by simp) z
  have hdB := (contDiff_weylB4 a₀ N q).differentiable (by simp) z
  have hdUr := (contDiff_pderiv4_global 1 (contDiff_weylU4 N q)).differentiable (by simp) z
  have hdUy := (contDiff_pderiv4_global 2 (contDiff_weylU4 N q)).differentiable (by simp) z
  have hdX := (contDiff_weylX4 a₀ N q).differentiable (by simp) z
  have hdC := (contDiff_weylC4 a₀ N q).differentiable (by simp) z
  have hdS := (contDiff_weylS4 a₀ N q).differentiable (by simp) z
  have hdAp := (contDiff_weylAp4 a₀ N q).differentiable (by simp) z
  have hdr := differentiableAt_coord4 1 z
  have hdy := differentiableAt_coord4 2 z
  have h1my2 : DifferentiableAt ℝ (fun w' : Vec4 => 1 - (w' 2) ^ 2) z :=
    (differentiableAt_const 1).fun_sub (hdy.fun_pow 2)
  have hdWr0 : DifferentiableAt ℝ (weylWr0_4 a₀ N q) z :=
    (((hdr.fun_mul hdUr).fun_mul hdAp).fun_add (hdX.const_mul a₀)).const_mul 2
  have hdWr1 : DifferentiableAt ℝ (weylWr1_4 a₀ N q) z :=
    (hdX.const_mul 2).fun_mul ((((hdC.const_mul 2).fun_mul h1my2).fun_mul hdUy).fun_sub hdS)
  have hdWy0 : DifferentiableAt ℝ (weylWy0_4 a₀ N q) z :=
    ((hdUy.fun_mul hdAp).fun_sub (hdC.fun_mul hdS)).const_mul 2
  have hdWy1 : DifferentiableAt ℝ (weylWy1_4 a₀ N q) z :=
    (hdC.const_mul (-2)).fun_mul ((((hdr.const_mul 2).fun_mul hdUr).fun_mul hdX).add_const a₀)
  have hdb1 : DifferentiableAt ℝ (weylB1_4 a₀ N q) z := hdX.add_const a₀
  have hdb2 : DifferentiableAt ℝ (weylB2_4 a₀ N q) z := ((hdy.fun_mul hdC).fun_add hdS).fun_neg
  have hdB2re : DifferentiableAt ℝ (weylB2re4 a₀ N q) z := (hdb1.fun_pow 2).fun_sub (hdb2.fun_pow 2)
  have hdB2im : DifferentiableAt ℝ (weylB2im4 a₀ N q) z := (hdb1.const_mul 2).fun_mul hdb2
  have hEU1 := (pderiv4_weylEU2_EV2 N q z 1).1
  have hEU2 := (pderiv4_weylEU2_EV2 N q z 2).1
  have hB_eq : weylB4 a₀ N q z = (weylB1_4 a₀ N q z) ^ 2 + (weylB2_4 a₀ N q z) ^ 2 := by
    change distortedExtremalKerrB a₀ N q (z 1) (z 2) = _
    rw [distortedExtremalKerrB_eq_Bh]
    unfold weylB1_4 weylB2_4 weylX4 weylC4 weylS4; ring
  -- Radial second derivative identity
  have hev_r : (fun w' : Vec4 => w' 1 * pderiv4 1 (weylF4 a₀ N q) w') =ᶠ[𝓝 z]
      fun w' => (weylEU2_4 N q w' *
        (weylWr0_4 a₀ N q w' * weylB2re4 a₀ N q w' +
         weylWr1_4 a₀ N q w' * weylB2im4 a₀ N q w')) / (weylB4 a₀ N q w') ^ 2 := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with w' hw'
    exact (pderiv4_weylF4_Psi4 (weylB4_pos_of_mem_reg hw')).1
  have hev_y : pderiv4 2 (weylF4 a₀ N q) =ᶠ[𝓝 z]
      fun w' => (weylEU2_4 N q w' *
        (weylWy0_4 a₀ N q w' * weylB2re4 a₀ N q w' +
         weylWy1_4 a₀ N q w' * weylB2im4 a₀ N q w')) / (weylB4 a₀ N q w') ^ 2 := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with w' hw'
    exact (pderiv4_weylF4_Psi4 (weylB4_pos_of_mem_reg hw')).2.2.1
  have hd_Nr : DifferentiableAt ℝ (fun w' =>
      weylWr0_4 a₀ N q w' * weylB2re4 a₀ N q w' +
      weylWr1_4 a₀ N q w' * weylB2im4 a₀ N q w') z :=
    (hdWr0.fun_mul hdB2re).fun_add (hdWr1.fun_mul hdB2im)
  have hd_Ny : DifferentiableAt ℝ (fun w' =>
      weylWy0_4 a₀ N q w' * weylB2re4 a₀ N q w' +
      weylWy1_4 a₀ N q w' * weylB2im4 a₀ N q w') z :=
    (hdWy0.fun_mul hdB2re).fun_add (hdWy1.fun_mul hdB2im)
  have h2_rad :
      (z 1) ^ 2 * pderiv4 1 (pderiv4 1 (weylF4 a₀ N q)) z +
        2 * z 1 * pderiv4 1 (weylF4 a₀ N q) z =
      weylEU2_4 N q z *
        ((((1 + 2 * z 1 * pderiv4 1 (weylU4 N q) z) *
            (weylWr0_4 a₀ N q z * weylB2re4 a₀ N q z +
              weylWr1_4 a₀ N q z * weylB2im4 a₀ N q z) +
           ((z 1 * pderiv4 1 (weylWr0_4 a₀ N q) z) * weylB2re4 a₀ N q z +
             (z 1 * pderiv4 1 (weylWr1_4 a₀ N q) z) * weylB2im4 a₀ N q z) +
           (weylWr0_4 a₀ N q z * (z 1 * pderiv4 1 (weylB2re4 a₀ N q) z) +
             weylWr1_4 a₀ N q z * (z 1 * pderiv4 1 (weylB2im4 a₀ N q) z))) *
          weylB4 a₀ N q z) -
          2 * (weylWr0_4 a₀ N q z * weylB2re4 a₀ N q z +
            weylWr1_4 a₀ N q z * weylB2im4 a₀ N q z) *
            (z 1 * pderiv4 1 (weylB4 a₀ N q) z)) / (weylB4 a₀ N q z) ^ 3 := by
    have hprod : pderiv4 1 (fun w' : Vec4 => w' 1 * pderiv4 1 (weylF4 a₀ N q) w') z =
        pderiv4 1 (weylF4 a₀ N q) z + z 1 * pderiv4 1 (pderiv4 1 (weylF4 a₀ N q)) z := by
      rw [pderiv4_mul hdr hd_fr 1, pderiv4_coord 1 1 z]; simp
    have hrew : (z 1) ^ 2 * pderiv4 1 (pderiv4 1 (weylF4 a₀ N q)) z +
        2 * z 1 * pderiv4 1 (weylF4 a₀ N q) z =
        z 1 * (pderiv4 1 (weylF4 a₀ N q) z +
          z 1 * pderiv4 1 (pderiv4 1 (weylF4 a₀ N q)) z) +
        (z 1 * pderiv4 1 (weylF4 a₀ N q) z) := by ring
    rw [hrew, ← hprod, pderiv4_eq_of_eventuallyEq hev_r 1, hfr]
    rw [pderiv4_div (hdEU.fun_mul hd_Nr) (hdB.fun_pow 2) hBh2 1,
      pderiv4_mul hdEU hd_Nr 1, hEU1,
      pderiv4_add (hdWr0.fun_mul hdB2re) (hdWr1.fun_mul hdB2im) 1,
      pderiv4_mul hdWr0 hdB2re 1, pderiv4_mul hdWr1 hdB2im 1,
      pderiv4_sq hdB 1]
    field_simp [hBh]; ring
  have h2_pol :
      (1 - (z 2) ^ 2) * pderiv4 2 (pderiv4 2 (weylF4 a₀ N q)) z -
        2 * z 2 * pderiv4 2 (weylF4 a₀ N q) z =
      weylEU2_4 N q z *
        ((((2 * (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z - 2 * z 2) *
            (weylWy0_4 a₀ N q z * weylB2re4 a₀ N q z +
              weylWy1_4 a₀ N q z * weylB2im4 a₀ N q z) +
           (((1 - (z 2) ^ 2) * pderiv4 2 (weylWy0_4 a₀ N q) z) * weylB2re4 a₀ N q z +
             ((1 - (z 2) ^ 2) * pderiv4 2 (weylWy1_4 a₀ N q) z) * weylB2im4 a₀ N q z) +
           (weylWy0_4 a₀ N q z * ((1 - (z 2) ^ 2) * pderiv4 2 (weylB2re4 a₀ N q) z) +
             weylWy1_4 a₀ N q z * ((1 - (z 2) ^ 2) * pderiv4 2 (weylB2im4 a₀ N q) z))) *
          weylB4 a₀ N q z) -
          2 * (weylWy0_4 a₀ N q z * weylB2re4 a₀ N q z +
            weylWy1_4 a₀ N q z * weylB2im4 a₀ N q z) *
            ((1 - (z 2) ^ 2) * pderiv4 2 (weylB4 a₀ N q) z)) / (weylB4 a₀ N q z) ^ 3 := by
    rw [pderiv4_eq_of_eventuallyEq hev_y 2, hfy]
    rw [pderiv4_div (hdEU.fun_mul hd_Ny) (hdB.fun_pow 2) hBh2 2,
      pderiv4_mul hdEU hd_Ny 2, hEU2,
      pderiv4_add (hdWy0.fun_mul hdB2re) (hdWy1.fun_mul hdB2im) 2,
      pderiv4_mul hdWy0 hdB2re 2, pderiv4_mul hdWy1 hdB2im 2,
      pderiv4_sq hdB 2]
    field_simp [hBh]; ring
  have hw_sq :
      (weylF4 a₀ N q z) ^ 4 *
        ((z 1) ^ 2 * (pderiv4 1 (weylW4 a₀ N q) z) ^ 2 +
          (1 - (z 2) ^ 2) * (pderiv4 2 (weylW4 a₀ N q) z) ^ 2) =
      (z 1) ^ 2 * (1 - (z 2) ^ 2) *
        ((z 1 * pderiv4 1 (weylPsi4 a₀ N q) z) ^ 2 +
          (1 - (z 2) ^ 2) * (pderiv4 2 (weylPsi4 a₀ N q) z) ^ 2) := by
    have hw1 : (weylF4 a₀ N q z) ^ 4 * ((z 1) ^ 2 * (pderiv4 1 (weylW4 a₀ N q) z) ^ 2) =
        (z 1) ^ 2 * ((weylF4 a₀ N q z) ^ 2 * pderiv4 1 (weylW4 a₀ N q) z) ^ 2 := by ring
    have hw2 : (weylF4 a₀ N q z) ^ 4 * ((1 - (z 2) ^ 2) * (pderiv4 2 (weylW4 a₀ N q) z) ^ 2) =
        (1 - (z 2) ^ 2) * ((weylF4 a₀ N q z) ^ 2 * pderiv4 2 (weylW4 a₀ N q) z) ^ 2 := by ring
    rw [mul_add, hw1, hw2, htw1, htw2]; ring
  have hf_r_sq : (z 1) ^ 2 * (pderiv4 1 (weylF4 a₀ N q) z) ^ 2 =
      (z 1 * pderiv4 1 (weylF4 a₀ N q) z) ^ 2 := by ring
  unfold wpErnstF
  have hgrp :
      (z 1) ^ 2 * pderiv4 1 (pderiv4 1 (weylF4 a₀ N q)) z +
        2 * z 1 * pderiv4 1 (weylF4 a₀ N q) z +
        (1 - (z 2) ^ 2) * pderiv4 2 (pderiv4 2 (weylF4 a₀ N q)) z -
        2 * z 2 * pderiv4 2 (weylF4 a₀ N q) z =
      ((z 1) ^ 2 * pderiv4 1 (pderiv4 1 (weylF4 a₀ N q)) z +
        2 * z 1 * pderiv4 1 (weylF4 a₀ N q) z) +
      ((1 - (z 2) ^ 2) * pderiv4 2 (pderiv4 2 (weylF4 a₀ N q)) z -
        2 * z 2 * pderiv4 2 (weylF4 a₀ N q) z) := by ring
  rw [hgrp, hw_sq, hf_r_sq, h2_rad, h2_pol, hfr, hpsir, hfy, hpsiy]
  have hnum_r := complex_second_deriv_r_num
    (weylB1_4 a₀ N q z) (weylB2_4 a₀ N q z)
    (weylX4 a₀ N q z - 2 * a₀ * (1 - (z 2) ^ 2) *
      (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z))
    (-(z 2 * (2 * weylS4 a₀ N q z *
        (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
          (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) +
      2 * weylC4 a₀ N q z *
        (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
          (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)))
    (weylWr0_4 a₀ N q z) (weylWr1_4 a₀ N q z)
    (z 1 * pderiv4 1 (weylWr0_4 a₀ N q) z)
    (z 1 * pderiv4 1 (weylWr1_4 a₀ N q) z)
    (z 1 * pderiv4 1 (weylU4 N q) z)
  have hnum_y := complex_second_deriv_y_num
    (weylB1_4 a₀ N q z) (weylB2_4 a₀ N q z)
    ((1 - (z 2) ^ 2) * (2 * a₀ *
      (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
        (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)))
    (-(1 - (z 2) ^ 2) * (weylC4 a₀ N q z +
      z 2 * (2 * weylS4 a₀ N q z *
        (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) +
      2 * weylC4 a₀ N q z *
        (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)))
    (weylWy0_4 a₀ N q z) (weylWy1_4 a₀ N q z)
    ((1 - (z 2) ^ 2) * pderiv4 2 (weylWy0_4 a₀ N q) z)
    ((1 - (z 2) ^ 2) * pderiv4 2 (weylWy1_4 a₀ N q) z)
    (pderiv4 2 (weylU4 N q) z) (z 2)
  have hnum_sq := complex_diff_sq_pair
    (weylWr0_4 a₀ N q z) (weylWr1_4 a₀ N q z)
    (weylWy0_4 a₀ N q z) (weylWy1_4 a₀ N q z)
    (1 - (z 2) ^ 2) (weylB1_4 a₀ N q z) (weylB2_4 a₀ N q z)
  dsimp only at hnum_r hnum_y hnum_sq
  rw [hrB2re, hrB2im, hmB2re, hmB2im, hrDrB, hDyB]
  unfold weylF4
  field_simp [hBh]
  unfold weylB2re4 weylB2im4
  rw [hB_eq]
  have hDrB_eq :
      2 * (weylX4 a₀ N q z + a₀) *
          (weylX4 a₀ N q z - 2 * a₀ * (1 - (z 2) ^ 2) *
            (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) +
        2 * (z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) *
          (z 2 * (2 * weylS4 a₀ N q z *
              (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) +
            2 * weylC4 a₀ N q z *
              (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) =
      2 * weylB1_4 a₀ N q z *
          (weylX4 a₀ N q z - 2 * a₀ * (1 - (z 2) ^ 2) *
            (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) +
        2 * weylB2_4 a₀ N q z *
          (-(z 2 * (2 * weylS4 a₀ N q z *
              (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) +
            2 * weylC4 a₀ N q z *
              (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z))) := by
    unfold weylB1_4 weylB2_4; ring
  have hDyB_eq :
      (1 - (z 2) ^ 2) *
        (2 * (weylX4 a₀ N q z + a₀) *
            (2 * a₀ * (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
              (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) +
          2 * (z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) *
            (weylC4 a₀ N q z +
              z 2 * (2 * weylS4 a₀ N q z *
                (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) +
              2 * weylC4 a₀ N q z *
                (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z))) =
      2 * weylB1_4 a₀ N q z *
          ((1 - (z 2) ^ 2) * (2 * a₀ *
            (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
              (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z))) +
        2 * weylB2_4 a₀ N q z *
          (-(1 - (z 2) ^ 2) * (weylC4 a₀ N q z +
            z 2 * (2 * weylS4 a₀ N q z *
              (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) +
            2 * weylC4 a₀ N q z *
              (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z))) := by
    unfold weylB1_4 weylB2_4; ring
  have hstep1 :
      weylA4 a₀ N q z *
        ((((1 + 2 * (z 1 * pderiv4 1 (weylU4 N q) z)) *
              (weylWr0_4 a₀ N q z * ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) +
                weylWr1_4 a₀ N q z * (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) +
             ((z 1 * pderiv4 1 (weylWr0_4 a₀ N q) z) *
                ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) +
               (z 1 * pderiv4 1 (weylWr1_4 a₀ N q) z) *
                (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) +
             (weylWr0_4 a₀ N q z *
                (2 * weylB1_4 a₀ N q z *
                  (weylX4 a₀ N q z - 2 * a₀ * (1 - (z 2) ^ 2) *
                    (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) -
                 2 * weylB2_4 a₀ N q z *
                  (-(z 2 * (2 * weylS4 a₀ N q z *
                      (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                        (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) +
                    2 * weylC4 a₀ N q z *
                      (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                        (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)))) +
               weylWr1_4 a₀ N q z *
                (2 * (weylX4 a₀ N q z - 2 * a₀ * (1 - (z 2) ^ 2) *
                    (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) *
                  weylB2_4 a₀ N q z +
                 2 * weylB1_4 a₀ N q z *
                  (-(z 2 * (2 * weylS4 a₀ N q z *
                      (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                        (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) +
                    2 * weylC4 a₀ N q z *
                      (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                        (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)))))) *
            ((weylB1_4 a₀ N q z) ^ 2 + (weylB2_4 a₀ N q z) ^ 2) -
          2 * (weylWr0_4 a₀ N q z * ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) +
              weylWr1_4 a₀ N q z * (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) *
            (2 * (weylX4 a₀ N q z + a₀) *
                (weylX4 a₀ N q z - 2 * a₀ * (1 - (z 2) ^ 2) *
                  (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) +
              2 * (z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) *
                (z 2 * (2 * weylS4 a₀ N q z *
                    (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                      (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) +
                  2 * weylC4 a₀ N q z *
                    (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                      (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)))) +
        ((((2 * (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z - 2 * z 2) *
              (weylWy0_4 a₀ N q z * ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) +
                weylWy1_4 a₀ N q z * (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) +
             (((1 - (z 2) ^ 2) * pderiv4 2 (weylWy0_4 a₀ N q) z) *
                ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) +
               ((1 - (z 2) ^ 2) * pderiv4 2 (weylWy1_4 a₀ N q) z) *
                (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) +
             (weylWy0_4 a₀ N q z *
                (2 * weylB1_4 a₀ N q z *
                  ((1 - (z 2) ^ 2) * (2 * a₀ *
                    (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                      (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z))) -
                 2 * weylB2_4 a₀ N q z *
                  (-(1 - (z 2) ^ 2) * (weylC4 a₀ N q z +
                    z 2 * (2 * weylS4 a₀ N q z *
                      (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) +
                    2 * weylC4 a₀ N q z *
                      (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)))) +
               weylWy1_4 a₀ N q z *
                (2 * ((1 - (z 2) ^ 2) * (2 * a₀ *
                    (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                      (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z))) *
                  weylB2_4 a₀ N q z +
                 2 * weylB1_4 a₀ N q z *
                  (-(1 - (z 2) ^ 2) * (weylC4 a₀ N q z +
                    z 2 * (2 * weylS4 a₀ N q z *
                      (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) +
                    2 * weylC4 a₀ N q z *
                      (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)))))) *
            ((weylB1_4 a₀ N q z) ^ 2 + (weylB2_4 a₀ N q z) ^ 2)) -
          2 * (weylWy0_4 a₀ N q z * ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) +
              weylWy1_4 a₀ N q z * (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) *
            ((1 - (z 2) ^ 2) *
              (2 * (weylX4 a₀ N q z + a₀) *
                  (2 * a₀ * (z 2 * z 1 * pderiv4 1 (weylU4 N q) z +
                    (1 - (z 2) ^ 2) * pderiv4 2 (weylU4 N q) z)) +
                2 * (z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) *
                  (weylC4 a₀ N q z +
                    z 2 * (2 * weylS4 a₀ N q z *
                      (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)) +
                    2 * weylC4 a₀ N q z *
                      (-(z 1 * pderiv4 1 (weylU4 N q) z) + z 2 * pderiv4 2 (weylU4 N q) z)))))) -
      (((weylWr0_4 a₀ N q z * ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) +
          weylWr1_4 a₀ N q z * (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) ^ 2 -
        (weylWr1_4 a₀ N q z * ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) -
          weylWr0_4 a₀ N q z * (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) ^ 2) +
       (1 - (z 2) ^ 2) *
        ((weylWy0_4 a₀ N q z * ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) +
          weylWy1_4 a₀ N q z * (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) ^ 2 -
         (weylWy1_4 a₀ N q z * ((weylB1_4 a₀ N q z) ^ 2 - (weylB2_4 a₀ N q z) ^ 2) -
          weylWy0_4 a₀ N q z * (2 * weylB1_4 a₀ N q z * weylB2_4 a₀ N q z)) ^ 2)) = 0 := by
    rw [hDrB_eq, hDyB_eq, hnum_r, hnum_y, hnum_sq]
    rw [hrWr0, hrWr1, hmWy0, hmWy1]
    have hA_def : weylA4 a₀ N q z =
        (weylX4 a₀ N q z) ^ 2 - (1 - (z 2) ^ 2) * (weylC4 a₀ N q z) ^ 2 := rfl
    have hb1 : weylX4 a₀ N q z + a₀ = weylB1_4 a₀ N q z := rfl
    have hb2 : -(z 2 * weylC4 a₀ N q z + weylS4 a₀ N q z) = weylB2_4 a₀ N q z := rfl
    rw [← hA_def, hb1, hb2] at hid_re hid_im
    unfold weylWr0_4 weylWr1_4 weylWy0_4 weylWy1_4 weylAp4
    linear_combination
      ((weylB1_4 a₀ N q z) ^ 3 - 3 * weylB1_4 a₀ N q z * (weylB2_4 a₀ N q z) ^ 2) * hid_re +
      (3 * (weylB1_4 a₀ N q z) ^ 2 * weylB2_4 a₀ N q z - (weylB2_4 a₀ N q z) ^ 3) * hid_im
  linear_combination
    (z 1) ^ 2 * (1 - (z 2) ^ 2) * (weylEU2_4 N q z) ^ 2 * hstep1

/-- All 16 components of `ricci4 (weylPapapetrouMetric4 (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q))`
vanish at every `z ∈ weylRegDomain4 a₀ N q`. -/
theorem ricci4_weyl_eq_zero {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {z : Vec4}
    (hz : z ∈ weylRegDomain4 a₀ N q) :
    ∀ μ ν : Fin 4,
      ricci4 (weylPapapetrouMetric4 (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q)) z μ ν = 0 :=
  ricci4_weylPapapetrou_eq_zero
    (isWeylPapapetrouTripleOn_weylRegDomain4 a₀ N q) hz
    (wpErnstF_weyl_eq_zero hz)
    (wpErnstW_weyl_eq_zero hz)
    (wpQuad12_weyl_eq_zero hz)
    (wpQuadDiff_weyl_eq_zero hz)
    (wpQuadSum_weyl_eq_zero hz)

/-! ### 8. Two-sided Eddington–Finkelstein pullback and analytic isolated-zeros continuation -/

lemma mkVec4_eq_sum_basisVec4 (c₀ c₁ c₂ c₃ : ℝ) :
    mkVec4 c₀ c₁ c₂ c₃ =
      c₀ • basisVec4 0 + c₁ • basisVec4 1 + c₂ • basisVec4 2 + c₃ • basisVec4 3 := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply]
  fin_cases i <;> simp

/-- Two-sided Eddington–Finkelstein-to-Weyl–Papapetrou coordinate map `(v, r, y, φ) ↦ (t, r, y, φ_WP)`
defined smoothly on both `{r > 0}` and `{r < 0}` via `Real.log r`. -/
def efToWeyl4 (a₀ : ℝ) (x : Vec4) : Vec4 :=
  mkVec4
    (-2 * a₀ * x 3 - x 1 - 2 * a₀ * Real.log (x 1))
    (x 1)
    (x 2)
    (-x 3 - a₀ * x 0 - a₀ / x 1)

lemma mapsTo_efToWeyl4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    MapsTo (efToWeyl4 a₀) (weylRegDomain4 a₀ N q) (weylRegDomain4 a₀ N q) := by
  intro x hx
  refine ⟨by simpa [efToWeyl4] using hx.1,
    by simpa [efToWeyl4] using hx.2.1,
    by simpa [efToWeyl4, weylA4] using hx.2.2⟩

lemma contDiffOn_efToWeyl4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (efToWeyl4 a₀) (weylRegDomain4 a₀ N q) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => Real.log (x 1))
      (weylRegDomain4 a₀ N q) := by
    intro x hx
    exact ((Real.contDiffAt_log.mpr hx.1).comp x (contDiffAt_coord4 1 x)).contDiffWithinAt
  have hdiv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => a₀ / x 1)
      (weylRegDomain4 a₀ N q) :=
    contDiffOn_const.div (contDiffOn_coord4 1 _) (fun _ hx => hx.1)
  have hc0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => -2 * a₀ * x 3 - x 1 - 2 * a₀ * Real.log (x 1))
      (weylRegDomain4 a₀ N q) :=
    (((contDiffOn_const.mul (contDiffOn_coord4 3 _)).sub (contDiffOn_coord4 1 _)).sub
      (contDiffOn_const.mul hlog))
  have hc3 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => -x 3 - a₀ * x 0 - a₀ / x 1)
      (weylRegDomain4 a₀ N q) :=
    (((contDiffOn_coord4 3 _).neg.sub (contDiffOn_const.mul (contDiffOn_coord4 0 _))).sub hdiv)
  have hfn : efToWeyl4 a₀ = fun x : Vec4 =>
      (-2 * a₀ * x 3 - x 1 - 2 * a₀ * Real.log (x 1)) • basisVec4 0 +
      (x 1) • basisVec4 1 +
      (x 2) • basisVec4 2 +
      (-x 3 - a₀ * x 0 - a₀ / x 1) • basisVec4 3 := by
    ext x i
    rw [efToWeyl4, mkVec4_eq_sum_basisVec4]
  rw [hfn]
  exact (((hc0.smul (contDiffOn_const (c := basisVec4 0))).add
    ((contDiffOn_coord4 1 _).smul (contDiffOn_const (c := basisVec4 1)))).add
    ((contDiffOn_coord4 2 _).smul (contDiffOn_const (c := basisVec4 2)))).add
    (hc3.smul (contDiffOn_const (c := basisVec4 3)))

lemma jacobianMat4_efToWeyl4 {a₀ : ℝ} {x : Vec4} (hr : x 1 ≠ 0) :
    jacobianMat4 (efToWeyl4 a₀) x =
      !![0,    -1 - 2 * a₀ / x 1, 0, -2 * a₀;
         0,    1,                 0, 0;
         0,    0,                 1, 0;
         -a₀,  a₀ / (x 1) ^ 2,    0, -1] := by
  have hlog_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => Real.log (z 1)) x :=
    (Real.contDiffAt_log.mpr hr).comp x (contDiffAt_coord4 1 x)
  have hlog_diff : DifferentiableAt ℝ (fun z : Vec4 => Real.log (z 1)) x :=
    hlog_cd.differentiableAt (by simp)
  have hlog_1 : pderiv4 1 (fun z : Vec4 => Real.log (z 1)) x = 1 / x 1 := by
    apply pderiv4_eq_of_hasDerivAt hlog_diff
    have hfn : (fun t : ℝ => Real.log ((x + t • basisVec4 1) 1)) =
        fun t : ℝ => Real.log (x 1 + t) := by
      ext t; rw [shift_basisVec4_apply]; simp
    rw [hfn, one_div]
    have hd1 : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hd2 : HasDerivAt Real.log (x 1 + 0)⁻¹ (x 1 + 0) :=
      Real.hasDerivAt_log (by simpa using hr)
    have hcomp : HasDerivAt (Real.log ∘ fun t : ℝ => x 1 + t) ((x 1 + 0)⁻¹ * 1) 0 :=
      HasDerivAt.comp (0 : ℝ) hd2 hd1
    rw [Function.comp_def] at hcomp
    simpa only [add_zero, mul_one] using hcomp
  have hlog_ne : ∀ a : Fin 4, a ≠ 1 → pderiv4 a (fun z : Vec4 => Real.log (z 1)) x = 0 := by
    intro a ha
    refine pderiv4_eq_zero_of_indep hlog_diff fun t => ?_
    dsimp only
    rw [shift_basisVec4_apply]
    simp only [Ne.symm ha, ↓reduceIte, add_zero]
  have hd0 := differentiableAt_coord4 0 x
  have hd1 := differentiableAt_coord4 1 x
  have hd2 := differentiableAt_coord4 2 x
  have hd3 := differentiableAt_coord4 3 x
  ext m a; revert m a
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    unfold jacobianMat4
  · change pderiv4 0 (fun z : Vec4 => -2 * a₀ * z 3 - z 1 - 2 * a₀ * Real.log (z 1)) x = _
    rw [pderiv4_sub ((hd3.const_mul (-2 * a₀)).fun_sub hd1) (hlog_diff.const_mul (2 * a₀)) 0,
      pderiv4_sub (hd3.const_mul (-2 * a₀)) hd1 0,
      pderiv4_const_mul hd3 (-2 * a₀) 0, pderiv4_const_mul hlog_diff (2 * a₀) 0,
      pderiv4_coord 0 3 x, pderiv4_coord 0 1 x, hlog_ne 0 (by decide)]; simp
  · change pderiv4 1 (fun z : Vec4 => -2 * a₀ * z 3 - z 1 - 2 * a₀ * Real.log (z 1)) x = _
    rw [pderiv4_sub ((hd3.const_mul (-2 * a₀)).fun_sub hd1) (hlog_diff.const_mul (2 * a₀)) 1,
      pderiv4_sub (hd3.const_mul (-2 * a₀)) hd1 1,
      pderiv4_const_mul hd3 (-2 * a₀) 1, pderiv4_const_mul hlog_diff (2 * a₀) 1,
      pderiv4_coord 1 3 x, pderiv4_coord 1 1 x, hlog_1]
    simp; ring
  · change pderiv4 2 (fun z : Vec4 => -2 * a₀ * z 3 - z 1 - 2 * a₀ * Real.log (z 1)) x = _
    rw [pderiv4_sub ((hd3.const_mul (-2 * a₀)).fun_sub hd1) (hlog_diff.const_mul (2 * a₀)) 2,
      pderiv4_sub (hd3.const_mul (-2 * a₀)) hd1 2,
      pderiv4_const_mul hd3 (-2 * a₀) 2, pderiv4_const_mul hlog_diff (2 * a₀) 2,
      pderiv4_coord 2 3 x, pderiv4_coord 2 1 x, hlog_ne 2 (by decide)]; simp
  · change pderiv4 3 (fun z : Vec4 => -2 * a₀ * z 3 - z 1 - 2 * a₀ * Real.log (z 1)) x = _
    rw [pderiv4_sub ((hd3.const_mul (-2 * a₀)).fun_sub hd1) (hlog_diff.const_mul (2 * a₀)) 3,
      pderiv4_sub (hd3.const_mul (-2 * a₀)) hd1 3,
      pderiv4_const_mul hd3 (-2 * a₀) 3, pderiv4_const_mul hlog_diff (2 * a₀) 3,
      pderiv4_coord 3 3 x, pderiv4_coord 3 1 x, hlog_ne 3 (by decide)]; simp
  · change pderiv4 0 (fun z : Vec4 => z 1) x = _; rw [pderiv4_coord 0 1 x]; simp
  · change pderiv4 1 (fun z : Vec4 => z 1) x = _; rw [pderiv4_coord 1 1 x]; simp
  · change pderiv4 2 (fun z : Vec4 => z 1) x = _; rw [pderiv4_coord 2 1 x]; simp
  · change pderiv4 3 (fun z : Vec4 => z 1) x = _; rw [pderiv4_coord 3 1 x]; simp
  · change pderiv4 0 (fun z : Vec4 => z 2) x = _; rw [pderiv4_coord 0 2 x]; simp
  · change pderiv4 1 (fun z : Vec4 => z 2) x = _; rw [pderiv4_coord 1 2 x]; simp
  · change pderiv4 2 (fun z : Vec4 => z 2) x = _; rw [pderiv4_coord 2 2 x]; simp
  · change pderiv4 3 (fun z : Vec4 => z 2) x = _; rw [pderiv4_coord 3 2 x]; simp
  · change pderiv4 0 (fun z : Vec4 => -z 3 - a₀ * z 0 - a₀ / z 1) x = _
    rw [pderiv4_sub (hd3.fun_neg.fun_sub (hd0.const_mul a₀))
        (differentiableAt_fun_div4 (differentiableAt_const a₀) hd1 hr) 0,
      pderiv4_sub hd3.fun_neg (hd0.const_mul a₀) 0, pderiv4_neg 0,
      pderiv4_const_mul hd0 a₀ 0,
      pderiv4_div (differentiableAt_const a₀) hd1 hr 0, pderiv4_const,
      pderiv4_coord 0 3 x, pderiv4_coord 0 0 x, pderiv4_coord 0 1 x]; simp
  · change pderiv4 1 (fun z : Vec4 => -z 3 - a₀ * z 0 - a₀ / z 1) x = _
    rw [pderiv4_sub (hd3.fun_neg.fun_sub (hd0.const_mul a₀))
        (differentiableAt_fun_div4 (differentiableAt_const a₀) hd1 hr) 1,
      pderiv4_sub hd3.fun_neg (hd0.const_mul a₀) 1, pderiv4_neg 1,
      pderiv4_const_mul hd0 a₀ 1,
      pderiv4_div (differentiableAt_const a₀) hd1 hr 1, pderiv4_const,
      pderiv4_coord 1 3 x, pderiv4_coord 1 0 x, pderiv4_coord 1 1 x]; simp; ring
  · change pderiv4 2 (fun z : Vec4 => -z 3 - a₀ * z 0 - a₀ / z 1) x = _
    rw [pderiv4_sub (hd3.fun_neg.fun_sub (hd0.const_mul a₀))
        (differentiableAt_fun_div4 (differentiableAt_const a₀) hd1 hr) 2,
      pderiv4_sub hd3.fun_neg (hd0.const_mul a₀) 2, pderiv4_neg 2,
      pderiv4_const_mul hd0 a₀ 2,
      pderiv4_div (differentiableAt_const a₀) hd1 hr 2, pderiv4_const,
      pderiv4_coord 2 3 x, pderiv4_coord 2 0 x, pderiv4_coord 2 1 x]; simp
  · change pderiv4 3 (fun z : Vec4 => -z 3 - a₀ * z 0 - a₀ / z 1) x = _
    rw [pderiv4_sub (hd3.fun_neg.fun_sub (hd0.const_mul a₀))
        (differentiableAt_fun_div4 (differentiableAt_const a₀) hd1 hr) 3,
      pderiv4_sub hd3.fun_neg (hd0.const_mul a₀) 3, pderiv4_neg 3,
      pderiv4_const_mul hd0 a₀ 3,
      pderiv4_div (differentiableAt_const a₀) hd1 hr 3, pderiv4_const,
      pderiv4_coord 3 3 x, pderiv4_coord 3 0 x, pderiv4_coord 3 1 x]; simp

lemma weylPapapetrouMetric4_efToWeyl4_eq {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ}
    {x : Vec4} (hx : x ∈ weylRegDomain4 a₀ N q) :
    weylPapapetrouMetric4 (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q) (efToWeyl4 a₀ x) =
      !![-Real.exp (2 * weylPotentialU N q (x 1) (x 2)) * weylErnstA a₀ N q (x 1) (x 2) /
           distortedExtremalKerrB a₀ N q (x 1) (x 2), 0, 0,
           2 * x 1 * weylErnstCt a₀ N q (x 1) (x 2) /
             distortedExtremalKerrB a₀ N q (x 1) (x 2);
         0,
           distortedExtremalKerrB a₀ N q (x 1) (x 2) *
             Real.exp (2 * weylPotentialV N q (x 1) (x 2)) /
             (Real.exp (2 * weylPotentialU N q (x 1) (x 2)) * (x 1) ^ 2), 0, 0;
         0, 0,
           distortedExtremalKerrB a₀ N q (x 1) (x 2) *
             Real.exp (2 * weylPotentialV N q (x 1) (x 2)) /
             (Real.exp (2 * weylPotentialU N q (x 1) (x 2)) * (1 - (x 2) ^ 2)), 0;
         2 * x 1 * weylErnstCt a₀ N q (x 1) (x 2) /
           distortedExtremalKerrB a₀ N q (x 1) (x 2), 0, 0,
           (x 1) ^ 2 * weylErnstDt a₀ N q (x 1) (x 2) /
             (Real.exp (2 * weylPotentialU N q (x 1) (x 2)) *
               distortedExtremalKerrB a₀ N q (x 1) (x 2))] := by
  have hr : x 1 ≠ 0 := hx.1
  have hy_pos : 0 < 1 - (x 2) ^ 2 := by have hlt := abs_lt.mp hx.2.1; nlinarith
  have hy_ne : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt hy_pos
  have hAh_ne : weylErnstA a₀ N q (x 1) (x 2) ≠ 0 := hx.2.2
  have hBh_ne : distortedExtremalKerrB a₀ N q (x 1) (x 2) ≠ 0 :=
    ne_of_gt (weylB4_pos_of_mem_reg hx)
  have hEU_ne : Real.exp (2 * weylPotentialU N q (x 1) (x 2)) ≠ 0 := Real.exp_ne_zero _
  have hADt := weylErnst_A_Dt_eq a₀ N q (x 1) (x 2)
  have hDt : weylErnstDt a₀ N q (x 1) (x 2) =
      ((1 - (x 2) ^ 2) * (distortedExtremalKerrB a₀ N q (x 1) (x 2)) ^ 2 -
        4 * (weylErnstCt a₀ N q (x 1) (x 2)) ^ 2) / weylErnstA a₀ N q (x 1) (x 2) := by
    field_simp [hAh_ne]; linarith
  have hwp_33 :
      -weylF4 a₀ N q (efToWeyl4 a₀ x) * (weylW4 a₀ N q (efToWeyl4 a₀ x)) ^ 2 +
        ((efToWeyl4 a₀ x) 1) ^ 2 * (1 - ((efToWeyl4 a₀ x) 2) ^ 2) /
          weylF4 a₀ N q (efToWeyl4 a₀ x) =
      (x 1) ^ 2 * weylErnstDt a₀ N q (x 1) (x 2) /
        (Real.exp (2 * weylPotentialU N q (x 1) (x 2)) *
          distortedExtremalKerrB a₀ N q (x 1) (x 2)) := by
    simp only [weylF4, weylW4, weylEU2_4, weylU4, liftRY4, weylA4, weylB4, weylCt4,
      efToWeyl4, mkVec4_one, mkVec4_two]
    rw [hDt]
    field_simp [hAh_ne, hBh_ne, hEU_ne]; ring
  ext i j; revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [weylPapapetrouMetric4, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
  · simp only [weylF4, weylEU2_4, weylU4, liftRY4, weylA4, weylB4, efToWeyl4,
      mkVec4_one, mkVec4_two]; ring
  · simp only [weylF4, weylW4, weylEU2_4, weylU4, liftRY4, weylA4, weylB4, weylCt4,
      efToWeyl4, mkVec4_one, mkVec4_two]
    field_simp [hAh_ne, hBh_ne, hEU_ne]
  · simp only [weylF4, weylM4, weylEU2_4, weylEV2_4, weylU4, weylV4, liftRY4, weylA4,
      weylB4, efToWeyl4, mkVec4_one, mkVec4_two]
    field_simp [hr, hAh_ne, hBh_ne, hEU_ne]
  · simp only [weylF4, weylM4, weylEU2_4, weylEV2_4, weylU4, weylV4, liftRY4, weylA4,
      weylB4, efToWeyl4, mkVec4_one, mkVec4_two]
    field_simp [hy_ne, hAh_ne, hBh_ne, hEU_ne]
  · simp only [weylF4, weylW4, weylEU2_4, weylU4, liftRY4, weylA4, weylB4, weylCt4,
      efToWeyl4, mkVec4_one, mkVec4_two]
    field_simp [hAh_ne, hBh_ne, hEU_ne]
  · exact hwp_33

lemma pullback_efToWeyl4_eq_distortedExtremalKerrMetric4 {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ}
    {x : Vec4} (hx : x ∈ weylRegDomain4 a₀ N q) :
    pullbackSym2_4 (efToWeyl4 a₀)
      (weylPapapetrouMetric4 (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q)) x =
    distortedExtremalKerrMetric4 a₀ N q x := by
  have hr : x 1 ≠ 0 := hx.1
  have hy_pos : 0 < 1 - (x 2) ^ 2 := by have hlt := abs_lt.mp hx.2.1; nlinarith
  have hy_ne : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt hy_pos
  have hBh_ne : distortedExtremalKerrB a₀ N q (x 1) (x 2) ≠ 0 :=
    ne_of_gt (weylB4_pos_of_mem_reg hx)
  have hEU_ne : Real.exp (2 * weylPotentialU N q (x 1) (x 2)) ≠ 0 := Real.exp_ne_zero _
  have hent := distortedExtremalKerrMetric4_entries a₀ N q x
  dsimp only at hent
  rcases hent with ⟨h00, h01, h10, h03, h30, h22, h33, h13, h31, h11,
    h02, h20, h12, h21, h23, h32⟩
  have hG13 : distortedExtremalKerrMetric4 a₀ N q x 1 3 =
      (-a₀ * x 1 * weylErnstDt a₀ N q (x 1) (x 2) -
        2 * a₀ * (2 * a₀ + x 1) * Real.exp (2 * weylPotentialU N q (x 1) (x 2)) ^ 2 *
          weylErnstA a₀ N q (x 1) (x 2) +
        2 * (-2 * a₀ ^ 2 + 2 * a₀ * x 1 + (x 1) ^ 2) *
          Real.exp (2 * weylPotentialU N q (x 1) (x 2)) *
          weylErnstCt a₀ N q (x 1) (x 2)) /
      (x 1 * (Real.exp (2 * weylPotentialU N q (x 1) (x 2)) *
        distortedExtremalKerrB a₀ N q (x 1) (x 2))) := by
    apply mul_left_cancel₀ hr
    rw [h13]; field_simp [hr, hEU_ne, hBh_ne]
  have hG31 : distortedExtremalKerrMetric4 a₀ N q x 3 1 =
      distortedExtremalKerrMetric4 a₀ N q x 1 3 := by
    apply mul_left_cancel₀ hr; rw [h31, h13]
  have hG11 : distortedExtremalKerrMetric4 a₀ N q x 1 1 =
      (a₀ ^ 2 * weylErnstDt a₀ N q (x 1) (x 2) +
        (distortedExtremalKerrB a₀ N q (x 1) (x 2)) ^ 2 *
          Real.exp (2 * weylPotentialV N q (x 1) (x 2)) -
        (2 * a₀ + x 1) ^ 2 * Real.exp (2 * weylPotentialU N q (x 1) (x 2)) ^ 2 *
          weylErnstA a₀ N q (x 1) (x 2) -
        4 * a₀ * (2 * a₀ + x 1) * Real.exp (2 * weylPotentialU N q (x 1) (x 2)) *
          weylErnstCt a₀ N q (x 1) (x 2)) /
      ((x 1) ^ 2 * (Real.exp (2 * weylPotentialU N q (x 1) (x 2)) *
        distortedExtremalKerrB a₀ N q (x 1) (x 2))) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    rw [h11]; field_simp [hr, hEU_ne, hBh_ne]
  unfold pullbackSym2_4
  rw [jacobianMat4_efToWeyl4 hr, weylPapapetrouMetric4_efToWeyl4_eq hx]
  ext i j; revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
      h00, h01, h10, h03, h30, h22, h33, hG31, hG13, hG11,
      h02, h20, h12, h21, h23, h32, mul_zero, zero_mul, add_zero, zero_add] <;>
    (field_simp [hr, hEU_ne, hBh_ne, hy_ne]; try ring)

theorem ricci4_distortedExtremalKerr_eq_zero_on_reg {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) {x : Vec4} (hx : x ∈ weylRegDomain4 a₀ N q) :
    ∀ μ ν : Fin 4, ricci4 (distortedExtremalKerrMetric4 a₀ N q) x μ ν = 0 := by
  intro μ ν
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hT := isWeylPapapetrouTripleOn_weylRegDomain4 a₀ N q
  have hU := hT.isOpen_V
  rw [← ricci4_congr_open hU (fun _ hy => pullback_efToWeyl4_eq_distortedExtremalKerrMetric4 hy)
    hx μ ν]
  have hg_smooth : ∀ a b : Fin 4, ContDiffOn ℝ 2
      (fun z => weylPapapetrouMetric4 (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q) z a b)
      (weylRegDomain4 a₀ N q) := by
    intro a b; revert a b
    have hr_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w' : Vec4 => w' 1) (weylRegDomain4 a₀ N q) :=
      contDiffOn_coord4 1 _
    have hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w' : Vec4 => w' 2) (weylRegDomain4 a₀ N q) :=
      contDiffOn_coord4 2 _
    have hfr2_ne : ∀ w' ∈ weylRegDomain4 a₀ N q, weylF4 a₀ N q w' * (w' 1) ^ 2 ≠ 0 :=
      fun w' hw' => mul_ne_zero (hT.f_ne w' hw') (pow_ne_zero 2 (hT.r_ne w' hw'))
    have hfy2_ne : ∀ w' ∈ weylRegDomain4 a₀ N q, weylF4 a₀ N q w' * (1 - (w' 2) ^ 2) ≠ 0 :=
      fun w' hw' => mul_ne_zero (hT.f_ne w' hw') (hT.one_sub_y_sq_ne hw')
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      dsimp only [weylPapapetrouMetric4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one]
    · exact hT.smooth_f.neg.of_le h2top
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hT.smooth_f.mul hT.smooth_w).of_le h2top
    · exact contDiffOn_const
    · exact (hT.smooth_M.div (hT.smooth_f.mul (hr_cd.pow 2)) hfr2_ne).of_le h2top
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hT.smooth_M.div (hT.smooth_f.mul (contDiffOn_const.sub (hy_cd.pow 2)))
        hfy2_ne).of_le h2top
    · exact contDiffOn_const
    · exact (hT.smooth_f.mul hT.smooth_w).of_le h2top
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact ((hT.smooth_f.neg.mul (hT.smooth_w.pow 2)).add
        (((hr_cd.pow 2).mul (contDiffOn_const.sub (hy_cd.pow 2))).div hT.smooth_f
          hT.f_ne)).of_le h2top
  have hJ : IsUnit (jacobianMat4 (efToWeyl4 a₀) x).det := by
    rw [isUnit_iff_ne_zero, jacobianMat4_efToWeyl4 hx.1, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
    have ha2 : 0 < a₀ ^ 2 := sq_pos_of_ne_zero (ne_of_gt ha₀)
    linarith
  have hz' : efToWeyl4 a₀ x ∈ weylRegDomain4 a₀ N q := mapsTo_efToWeyl4 a₀ N q hx
  have hG : IsUnit
      (weylPapapetrouMetric4 (weylF4 a₀ N q) (weylW4 a₀ N q) (weylM4 a₀ N q)
        (efToWeyl4 a₀ x)).det := by
    rw [isUnit_iff_ne_zero,
      det_weylPapapetrouMetric4 (hT.r_ne _ hz') (hT.one_sub_y_sq_ne hz') (hT.f_ne _ hz')]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (hT.M_ne _ hz')))
      (pow_ne_zero 2 (hT.f_ne _ hz'))
  rw [ricci4_pullback_on hU hU (mapsTo_efToWeyl4 a₀ N q)
    ((contDiffOn_efToWeyl4 a₀ N q).of_le h3top) hg_smooth
    (fun z _ => isSymm_weylPapapetrouMetric4 _ _ _ z) hx hJ hG μ ν]
  have h0 := ricci4_weyl_eq_zero hz'
  simp [h0]

lemma analyticOnNhd_weylErnstA_radial (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (y : ℝ) :
    AnalyticOnNhd ℝ (fun r : ℝ => weylErnstA a₀ N q r y) Set.univ := by
  intro r _
  have hPhi : AnalyticAt ℝ (fun s : ℝ => weylPotentialPhi N q s y) r := by
    unfold weylPotentialPhi
    exact Finset.analyticAt_fun_sum _ fun n _ =>
      ((analyticAt_const.mul (analyticAt_id.pow n)).mul analyticAt_const)
  have hSig : AnalyticAt ℝ (fun s : ℝ => weylPotentialSigma N q s y) r := by
    unfold weylPotentialSigma
    exact Finset.analyticAt_fun_sum _ fun n _ =>
      ((analyticAt_const.mul (analyticAt_id.pow n)).mul analyticAt_const)
  have hX : AnalyticAt ℝ (fun s : ℝ => weylErnstX a₀ N q s y) r := by
    unfold weylErnstX
    exact analyticAt_id.add (analyticAt_const.mul hSig)
  have hC : AnalyticAt ℝ (fun s : ℝ => weylErnstC a₀ N q s y) r := by
    unfold weylErnstC
    have he1 : AnalyticAt ℝ (fun s : ℝ => Real.exp (2 * weylPotentialPhi N q s y)) r :=
      (analyticAt_const.mul hPhi).rexp
    have he2 : AnalyticAt ℝ (fun s : ℝ => Real.exp (-2 * weylPotentialPhi N q s y)) r :=
      (analyticAt_const.mul hPhi).rexp
    exact analyticAt_const.mul (he1.add he2)
  unfold weylErnstA
  exact (hX.pow 2).sub (analyticAt_const.mul (hC.pow 2))

lemma eventually_weylErnstA_ne_zero_punctured {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) {y : ℝ} (hy : |y| < 1) (r₀ : ℝ) :
    ∀ᶠ r : ℝ in nhdsWithin r₀ ({r₀}ᶜ), r ≠ 0 ∧ weylErnstA a₀ N q r y ≠ 0 := by
  have hr_ne : ∀ᶠ r : ℝ in nhdsWithin r₀ ({r₀}ᶜ), r ≠ 0 := by
    by_cases hr₀ : r₀ = 0
    · subst hr₀; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne hr₀)
  have hA_ne : ∀ᶠ r : ℝ in nhdsWithin r₀ ({r₀}ᶜ), weylErnstA a₀ N q r y ≠ 0 := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ r : ℝ in nhdsWithin r₀ ({r₀}ᶜ), weylErnstA a₀ N q r y = 0 := by
      simpa only [not_ne_iff] using hnot
    have hzero_all := (analyticOnNhd_weylErnstA_radial a₀ N q y).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ r₀) hfreq (Set.mem_univ (0 : ℝ))
    change weylErnstA a₀ N q 0 y = 0 at hzero_all
    have hPhi0 : weylPotentialPhi N q 0 y = 0 := by rw [weylPotentialPhi_eq_r_sq_mul]; simp
    have hSig0 : weylPotentialSigma N q 0 y = 0 := by rw [weylPotentialSigma_eq_r_sq_mul]; simp
    have hA0 : weylErnstA a₀ N q 0 y = -a₀ ^ 2 * (1 - y ^ 2) := by
      unfold weylErnstA weylErnstX weylErnstC; simp [hPhi0, hSig0]; ring
    rw [hA0] at hzero_all
    have hy1 : 0 < 1 - y ^ 2 := by have hlt := abs_lt.mp hy; nlinarith
    have ha2 : 0 < a₀ ^ 2 := sq_pos_of_ne_zero (ne_of_gt ha₀)
    nlinarith
  exact hr_ne.and hA_ne

/-- **Exact 4D Pure-Vacuum Einstein Theorem for All-Multipole Distorted Extremal Kerr**:
For every `a₀ > 0`, `N : ℕ`, and arbitrary multipole sequence `q : ℕ → ℝ`, the division-free
two-sided horizon metric `distortedExtremalKerrMetric4 a₀ N q` is an open-domain `C^∞` 4D
Lorentzian (`(-, +, +, +)`) solution of `ricci4 (distortedExtremalKerrMetric4 a₀ N q) = 0`
everywhere on `distortedExtremalKerrDomain4 a₀ N q` (across both `{r = 0}` and `{Â = 0}`). -/
theorem satisfiesEinsteinVacuum4_distortedExtremalKerr {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    SatisfiesEinsteinVacuum4 (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) := by
  have hopen := isOpen_distortedExtremalKerrDomain4 a₀ N q
  have hsmooth := contDiffOn_distortedExtremalKerrMetric4 a₀ N q
  have hlor := isLorentzianMetric4_distortedExtremalKerr ha₀ N q
  have hdet : ∀ w ∈ distortedExtremalKerrDomain4 a₀ N q,
      (distortedExtremalKerrMetric4 a₀ N q w).det ≠ 0 :=
    fun w hw => ne_of_lt (hlor w hw).det_neg
  refine
    { isOpen_domain := hopen
      smooth := hsmooth
      lorentzian := hlor
      ricci_zero := ?_ }
  intro x hx μ ν
  let F : Vec4 → ℝ := fun w => ricci4 (distortedExtremalKerrMetric4 a₀ N q) w μ ν
  have hF_cont : ContinuousOn F (distortedExtremalKerrDomain4 a₀ N q) :=
    (contDiffOn_ricci4 hopen hsmooth hdet μ ν).continuousOn
  let γ : ℝ → Vec4 := fun r => x + (r - x 1) • basisVec4 1
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hγ_self : γ (x 1) = x := by simp [γ]
  have hF_at : ContinuousAt F (γ (x 1)) := by
    rw [hγ_self]; exact hF_cont.continuousAt (hopen.mem_nhds hx)
  have htend : Tendsto (F ∘ γ) (nhdsWithin (x 1) ({x 1}ᶜ)) (nhds (F x)) := by
    have hc : ContinuousAt (F ∘ γ) (x 1) := hF_at.comp hγ_cont.continuousAt
    simpa [Function.comp, hγ_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev_mem : ∀ᶠ r : ℝ in nhds (x 1), γ r ∈ distortedExtremalKerrDomain4 a₀ N q := by
    have hopen_pre : IsOpen (γ ⁻¹' distortedExtremalKerrDomain4 a₀ N q) :=
      hopen.preimage hγ_cont
    exact hopen_pre.mem_nhds (by simpa [hγ_self] using hx)
  have hev_reg := eventually_weylErnstA_ne_zero_punctured ha₀ N q hx.1 (x 1)
  have hev0 : (F ∘ γ) =ᶠ[nhdsWithin (x 1) ({x 1}ᶜ)] fun _ => (0 : ℝ) := by
    filter_upwards [nhdsWithin_le_nhds hev_mem, hev_reg] with r _ ⟨hr0, hAr⟩
    have hγ1 : (γ r) 1 = r := by
      have := shift_basisVec4_apply x 1 1 (r - x 1)
      simpa [γ] using this
    have hγ2 : (γ r) 2 = x 2 := by
      have := shift_basisVec4_apply x 1 2 (r - x 1)
      simpa [γ] using this
    have hmem_reg : γ r ∈ weylRegDomain4 a₀ N q :=
      ⟨by rwa [hγ1], by rw [hγ2]; exact hx.1, by dsimp [weylA4]; rwa [hγ1, hγ2]⟩
    exact ricci4_distortedExtremalKerr_eq_zero_on_reg ha₀ N q hmem_reg μ ν
  have htend0 : Tendsto (F ∘ γ) (nhdsWithin (x 1) ({x 1}ᶜ)) (nhds 0) :=
    tendsto_const_nhds.congr' hev0.symm
  exact tendsto_nhds_unique htend htend0

end TruthMines.BlackHoleUniqueness
