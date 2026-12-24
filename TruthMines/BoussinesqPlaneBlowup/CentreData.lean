import TruthMines.BoussinesqPlaneBlowup.RayReturn

/-!
# The centre of a stage

Along the label zero a stage is a path `F` of matrices of determinant one, together with the label gradient
`g` of the temperature. A wave with unit label covector `n` is stretched along `T = F n^⊥`, and its physical
covector is `K = (T₁, -T₀)`. The buoyancy acts on it with the strength `β = -g · n^⊥`.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup

open Ray

/-- The vector `M n^⊥`, with `n^⊥ = (-n₁, n₀)`. -/
def stretch (n : Fin 2 → ℝ) (M : Fin 2 → Fin 2 → ℝ) (i : Fin 2) : ℝ := M i 0 * -n 1 + M i 1 * n 0

/-- The strength of the buoyancy for a wave with covector `n`: `-g · n^⊥`. -/
def buoyAt (g n : Fin 2 → ℝ) : ℝ := -(g 0 * -n 1 + g 1 * n 0)

/-- The flow at the centre: a path of matrices of determinant one, bounded with two derivatives, with
a pressure Hessian of size at most `1/8`. -/
structure CentreFlow (Λ τ : ℝ) (g : Fin 2 → ℝ) (F F' F'' : MatPath) : Prop where
  path : IsPath τ F F' F''
  det : ∀ t ∈ Icc 0 τ, F t 0 0 * F t 1 1 - F t 0 1 * F t 1 0 = 1
  b0 : ∀ t ∈ Icc 0 τ, ∀ i j, |F t i j| ≤ Λ
  b1 : ∀ t ∈ Icc 0 τ, ∀ i j, |F' t i j| ≤ Λ
  b2 : ∀ t ∈ Icc 0 τ, ∀ i j, |F'' t i j| ≤ Λ
  g_le : ∀ i, |g i| ≤ Λ
  form : ∀ t ∈ Icc 0 τ, ∀ n : Fin 2 → ℝ,
    -(1 / 8) * (stretch n (F t) 0 ^ 2 + stretch n (F t) 1 ^ 2) ≤
      stretch n (F t) 0 * stretch n (F'' t) 0 + stretch n (F t) 1 * stretch n (F'' t) 1 +
        buoyAt g n * stretch n (F t) 1

/-- An amplitude `c` prescribed at the centre, for a wave with covector `n` that also carries the
temperature gradient `b n`. Up to the time `τ₂` no artificial force is needed, and the wave increases the
pressure Hessian by at most `ν`. -/
structure CentreAmp (τ τ₂ X ν b : ℝ) (g n : Fin 2 → ℝ) (F F' : MatPath) (c c' c'' : ℝ → ℝ) : Prop where
  d1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt c (c' t) (Icc 0 τ) t
  d2 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt c' (c'' t) (Icc 0 τ) t
  cont : ContinuousOn c'' (Icc 0 τ)
  start : c 0 = 0
  stop : c τ = 0
  b0 : ∀ t ∈ Icc 0 τ, |c t| ≤ X
  b1 : ∀ t ∈ Icc 0 τ, |c' t| ≤ X
  b2 : ∀ t ∈ Icc 0 τ, |c'' t| ≤ X
  eq : ∀ t ∈ Icc 0 τ₂, (stretch n (F t) 0 ^ 2 + stretch n (F t) 1 ^ 2) * c'' t +
    2 * (stretch n (F t) 0 * stretch n (F' t) 0 + stretch n (F t) 1 * stretch n (F' t) 1) * c' t =
      stretch n (F t) 1 * (buoyAt g n * c t + b)
  pres : ∀ t ∈ Icc 0 τ, -(buoyAt g n * c t + b) * stretch n (F t) 0 -
    2 * c' t * (stretch n (F' t) 0 * stretch n (F t) 1 - stretch n (F' t) 1 * stretch n (F t) 0) ≤ ν

/-- The flow with the wave added, `F (1 + c n^⊥ ⊗ n)`. -/
def waved (n : Fin 2 → ℝ) (c : ℝ) (M : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  M i j + c * stretch n M i * n j

/-- First derivative of `F (1 + c n^⊥ ⊗ n)`. -/
def waved' (n : Fin 2 → ℝ) (c c' : ℝ) (M M' : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  M' i j + (c' * stretch n M i + c * stretch n M' i) * n j

/-- Second derivative of `F (1 + c n^⊥ ⊗ n)`. -/
def waved'' (n : Fin 2 → ℝ) (c c' c'' : ℝ) (M M' M'' : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  M'' i j + (c'' * stretch n M i + 2 * c' * stretch n M' i + c * stretch n M'' i) * n j

/-- A path that is close, with two derivatives, to `F (1 + c n^⊥ ⊗ n)` on `[0, τ]`. -/
structure NearWaved (η τ : ℝ) (n : Fin 2 → ℝ) (F F' F'' : MatPath) (c c' c'' : ℝ → ℝ)
    (H H' H'' : MatPath) : Prop where
  n0 : ∀ t ∈ Icc 0 τ, ∀ i j, |H t i j - waved n (c t) (F t) i j| ≤ η
  n1 : ∀ t ∈ Icc 0 τ, ∀ i j, |H' t i j - waved' n (c t) (c' t) (F t) (F' t) i j| ≤ η
  n2 : ∀ t ∈ Icc 0 τ, ∀ i j,
    |H'' t i j - waved'' n (c t) (c' t) (c'' t) (F t) (F' t) (F'' t) i j| ≤ η

/-- `M₁ M₂⁻¹` for a matrix `M₂` of determinant one. -/
def relMat (M₁ M₂ : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  if j = 0 then M₁ i 0 * M₂ 1 1 - M₁ i 1 * M₂ 1 0 else M₁ i 1 * M₂ 0 0 - M₁ i 0 * M₂ 0 1

/-- **The centre of a stage that is ready for the next wave.** The last layer has formed at the time `T₀`, with
the tilt `δ`, the rotation `Ω` of the background and the size `G`. The next wave has the label covector `n`,
its physical covector at time `T₀` is `(lam, 0)`, and its amplitude is `w`. The flux of the next wave vanishes
at the time `T₀ + s`, where it is a layer with a tilt of size `√ε δ`. -/
structure ReadyCentre (Λ τ T₀ lam δ Ω G ε s : ℝ) (g n : Fin 2 → ℝ) (F F' F'' : MatPath)
    (w w' : ℝ → ℝ) : Prop where
  flow : CentreFlow Λ τ g F F' F''
  two_le : 2 ≤ Λ
  τ_le : τ ≤ 1
  T₀_nonneg : 0 ≤ T₀
  τ_eq : τ = T₀ + 23 / 5 / (δ * √G)
  unit : n 0 ^ 2 + n 1 ^ 2 = 1
  lam_ge : 1 / Λ ≤ lam
  align₀ : stretch n (F T₀) 0 = 0
  align₁ : stretch n (F T₀) 1 = lam
  δ_ge : 1 / Λ ≤ δ
  δ_le : δ ≤ 1 / 2 ^ 100
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 10 ^ 10
  Ω_ge : 1 / Λ ≤ Ω
  G_ge : 1 / δ ^ 2 ≤ G
  ratio : Ω / (δ ^ 2 * √G) ∈ Icc (19 / 100 : ℝ) (23 / 100)
  buoy_ge : G / 2 * lam ≤ buoyAt g n
  buoy_le : buoyAt g n ≤ 2 * G * lam
  w_zero : w 0 = 0
  w_d1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt w (w' t) (Icc 0 τ) t
  w_eq : ∀ t ∈ Icc 0 τ, HasDerivWithinAt
    (fun t => (stretch n (F t) 0 ^ 2 + stretch n (F t) 1 ^ 2) * w' t)
    (buoyAt g n * stretch n (F t) 1 * w t) (Icc 0 τ) t
  w_pos : ∀ t ∈ Ioc 0 τ, 0 < w t
  w_mono : ∀ t ∈ Icc 0 τ, 0 ≤ (stretch n (F t) 0 ^ 2 + stretch n (F t) 1 ^ 2) * w' t +
    (stretch n (F t) 0 * stretch n (F' t) 0 + stretch n (F t) 1 * stretch n (F' t) 1) * w t
  ret : Returns δ Ω G ε (buoyAt g n / lam) (fun s => relMat (F (T₀ + s)) (F T₀))
    (fun s => relMat (F' (T₀ + s)) (F T₀)) (fun s => relMat (F'' (T₀ + s)) (F T₀))
    (fun s => w (T₀ + s)) (fun s => w' (T₀ + s)) s

end TruthMines.BoussinesqPlaneBlowup
