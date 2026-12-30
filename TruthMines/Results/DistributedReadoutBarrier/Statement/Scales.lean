module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Ports

/-!
# A completeness versus soundness obstruction at every positive filter scale

For the NO upper bound it suffices that open input symbols are jointly uniform
for the two players. For the YES lower bound cut the exterior outgoing wires
of each tested player before joining them to free transmission tensors. In
this basis the remaining Bell indices have a flat marginal, and the emitted
symbols lie in the code when those remaining indices are clean.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

/-- The first open input stays uniform when the second input is restricted
to the transmitted code and its label is summed out. -/
def Port.flatAfter (P Q : Port d) (i j : Fin b) (v : Vec b d c q) : Prop :=
  ∀ f : Labels b d, ∀ a a',
    ∑ t : Letter d, P.cellMass i (Function.update f j t) (Q.retain j v) a =
    ∑ t : Letter d, P.cellMass i (Function.update f j t) (Q.retain j v) a'

def Port.freeAt (P : Port d) (i : Fin b) (W : Network n b d c q)
    (G : Op (Space b d c q)) (τ : ℝ) : Prop :=
  (P.kept.card : ℝ) ≤ τ * (P.k+1 : ℝ) ∧
  (∀ v, G *ᵥ P.retain i v = P.retain i (G *ᵥ v)) ∧ ∀ x, P.encoded i (W.raw x)

/-- A single-player test may include a second player as an identity factor.
There is no smallness assumption on the common amplitude per nonzero label. -/
def Network.scaleTest (W : Network n b d c q) (H : Op (Space b d c q))
    (ρ τ : ℝ) : Prop :=
  effect H ∧ ((∀ v : Vec b d c q, (∀ p, p.2.1 ≠ 0 → v p = 0) → H *ᵥ v = 0) ∨
  ∃ (V : View b c q) (i j : Fin b) (P Q : Port d) (G : Op (Space b d c q)),
    i ≠ j ∧ V.groups = {i,j} ∧ V.supports H ∧ W.privateOn V.qubits ∧
    8192 * ((V.reads ∩ W.active).image W.row).card ≤ n ∧
    W.grouped V.groups (fun _ => ρ) (d * ρ^2) ∧ G.IsHermitian ∧ G * G = G ∧
    (∀ x, G *ᵥ W.raw x = 0) ∧ (∀ v, H *ᵥ W.decorate 1 v = 0 ↔ G *ᵥ v = 0) ∧
    P.freeAt i W G τ ∧ Q.freeAt j W G τ ∧ ∀ x, P.flatAfter Q i j (W.raw x))

variable {l : ℕ}

def sector (s : Fin l → Bool) (v : Fin l → ℂ) : ℝ :=
  ∑ p, if s p then ‖v p‖^2 else 0

def both (s t : Fin l → Bool) : Fin l → Bool := fun p => s p && t p

/-- Coordinates for a set of contracted players. The output Hilbert space
has dimensions (m+1) × (r+1) × (r+1) × a. The first index labels other
bonds. The middle pair is the uncontracted output and its far input.
The final index includes the whole spectator system. -/
abbrev OpenIndex (m r a : ℕ) := Fin (m+1) × Fin (r+1) × Fin (r+1) × Fin a

def atBond {m r a : ℕ} (u : OpenIndex m r a → ℂ) (i : Fin (m+1)) : ℝ :=
  ∑ x : Fin (r+1), ∑ y : Fin (r+1), ∑ z : Fin a, ‖u (i,x,y,z)‖^2

/-- The Bell-coordinate identity holds on the full space. Only flatness of
the interior labels and support of the clean outgoing code refer to raw
kernel vectors. A single-site chart and a joint chart may use different
uncontracted dimensions. -/
def openChart (G : Op (Fin l)) (s : Fin l → Bool) (μ : ℝ) : Prop :=
  ∃ (m r a : ℕ) (K : Finset (Fin (r+1))) (U : Matrix (OpenIndex m r a) (Fin l) ℂ),
    (K.card : ℝ) ≤ μ * (r+1 : ℝ) * (m+1 : ℝ) ∧
    (∀ v, vectorNormSq (U *ᵥ v) = vectorNormSq v) ∧
    (∀ v, (r+1 : ℝ) * sector s v =
      ∑ z : Fin a, ‖∑ x : Fin (r+1), (U *ᵥ v) (0,x,x,z)‖^2) ∧
    ∀ v, G *ᵥ v = 0 →
      (∀ i j, atBond (U *ᵥ v) i = atBond (U *ᵥ v) j) ∧
      ∀ x ∉ K, ∀ y z, (U *ᵥ v) (0,x,y,z) = 0

def attenuation (ρ : ℝ) (s t : Fin l → Bool) (v : Fin l → ℂ) : Fin l → ℂ :=
  fun p => (if s p then (1 : ℂ) else (ρ : ℂ)) *
    (if t p then (1 : ℂ) else (ρ : ℂ)) * v p

/-- A terminal computational-basis rejection projector is diagonal in these
coordinates. The raw Choi state has a maximally mixed terminal wire. -/
structure EdgeRead (l : ℕ) where
  edge : Op (Fin l)
  reject : Fin l → Bool

def EdgeRead.valid (Y : EdgeRead l) (ρ μ : ℝ) : Prop :=
  Y.edge.IsHermitian ∧ Y.edge * Y.edge = Y.edge ∧
  ∃ (G : Op (Fin l)) (s t : Fin l → Bool),
    G.IsHermitian ∧ G * G = G ∧
    (∀ v, Y.edge *ᵥ v = 0 ↔ ∃ u, G *ᵥ u = 0 ∧ v = attenuation ρ s t u) ∧
    (∀ u, G *ᵥ u = 0 → 2 * sector Y.reject u = vectorNormSq u) ∧
    openChart G s μ ∧ openChart G t μ ∧ openChart G (both s t) (μ^2)

/-- The edge term and a single rejected output bit at one endpoint. A
three-way average of vertices, edges and outputs contains this contribution
after matching the endpoint distribution to the vertex distribution. -/
def EdgeRead.cost (Y : EdgeRead l) (v : Fin l → ℂ) : ℝ :=
  (energy Y.edge v + sector Y.reject v) / 3

/-- The NO upper bound and the simultaneous tradeoff hold at every scale.
If (d+1)τμ stays bounded and completeness energy tends to zero, NO energy
tends to zero whatever the scaling of ρ, including per-label rescaling. -/
def Claim.all_scales_barrier : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A : Instance n, A.sparse ∧
    (∀ ψ : Input n → ℂ, vectorNormSq ψ / 16 ≤ energy (source A) ψ) ∧
    (∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ r ∈ s, A.bit x r = 0) ∧
    ∀ (b d c q : ℕ) (W : Network n b d c q), W.realizes A → W.noise = 0 →
      vectorNormSq W.candidate = 1 ∧
      ∀ (m : ℕ) (H : Fin m → Op (Space b d c q)) (w : Fin m → ℝ) (ρ τ : ℝ),
        0 < ρ → 0 ≤ τ → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∀ i, W.scaleTest (H i) ρ τ) →
        let e := energy (∑ i, (w i : ℂ) • H i) W.candidate
        e ≤ 3 * (d+1 : ℝ) * τ * ρ^2 ∧
        ∀ (μ : ℝ), 0 ≤ μ → μ ≤ 1/8 →
          ∀ (l t : ℕ) (Y : Fin t → EdgeRead l) (p : Fin t → ℝ),
            (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, (Y i).valid ρ μ) →
            ∀ v : Fin l → ℂ, vectorNormSq v = 1 →
              e^2 ≤ 36 * (1 + 3 * (d+1 : ℝ) * τ * μ)^2 * ∑ i, p i * (Y i).cost v

end
end TruthMines.Results.DistributedReadoutBarrier
