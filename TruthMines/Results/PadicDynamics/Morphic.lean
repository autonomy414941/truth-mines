module

public import TruthMines.Results.PadicDynamics.Intervals
public import TruthMines.Results.PadicDynamics.TileTable
public import TruthMines.Results.PadicDynamics.Collatz

/-!
# Exclusion of morphic itineraries of exponential growth

The alphabet is arbitrary and finite. The substitution may erase
letters and the coding may identify them. We only require exponential
growth along a subsequence and that each coded iterate be a prefix.
There is no bound on factor complexity in this argument.
-/

public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith Cobham Morphism BetaExpansions Filter

variable {K A : Type} [Field K] [NumberField K] [Fintype A]
  {v w : Place K} {y : ℕ → K} {r t : ℤ → K} {d : ℕ → ℤ}
  {σ : A → List A} {a : A} {code : A → ℤ}

private theorem tiles_impossible [Sampling] {D M : ℕ} {W : A → ℕ → List ℤ}
    (H : Orbit v r t d y) (T : Tiles d W D M) (hD : 2 ≤ D) {h : ℕ}
    (hy : Large w y (fun n => h*n)) : False := by
  obtain ⟨τ,hτ,hl⟩ := T.anchor hD h
  have hm := H.moderate (i := τ) (L := h+M+2) (hτ.mono fun _ hn => hn.2)
  have hu : Large w y τ := by
    intro L
    obtain ⟨c,hc,hc'⟩ := hy (h+M+2+L)
    refine ⟨c,hc,?_⟩
    filter_upwards [hτ,hc'] with n hn hc'' i hi hi'
    apply hc'' i (hn.1.trans hi)
    rw [add_mul]
    omega
  obtain ⟨x,hx,hread⟩ := read_tiles H T hu
  apply impossible H hu hm hx
  intro L
  obtain ⟨l,k,e,hs,hk⟩ := hl L
  exact ⟨e,hk.mono fun _ hn => hn.2,hread l k e hs (hk.mono fun _ hn => hn.1)⟩

private theorem escaping_impossible (H : Orbit v r t d y) (hw : Escaping w y)
    (hg : Generates σ a code d) (he : Exponential σ a) : False := by
  obtain ⟨s,W,M,T⟩ := morphic_tiles hg he 2
  exact tiles_impossible H T le_rfl (h := 1) (w := w) (by
    simpa only [one_mul,show (fun n : ℕ => n) = id from rfl] using hw.large)

variable {c : Option Nat.Primes} [Algebra K (closureAt c)] {x : ℕ → closureAt c}

/-- A morphic affine coding of exponential growth at any complex
or p-adic embedding is in the coefficient field or transcendental. -/
theorem Coding.morphic (H : Coding c r t d x) (hg : Generates σ a code d)
    (he : Exponential σ a) :
    x 0 ∈ Set.range (algebraMap K (closureAt c)) ∨ Transcendental K (x 0) := by
  by_cases hr : x 0 ∈ Set.range (algebraMap K (closureAt c))
  · exact .inl hr
  right
  intro ha
  obtain ⟨L,_,_,v,w,r,t,y,h,hw⟩ := H.lift ha hr
  exact escaping_impossible h hw hg he

variable {p : ℕ} [Fact p.Prime] {a₁ b₁ : ℤ → ℤ} {z : ℕ → ℚ_[p]}

/-- A nonperiodic morphic itinerary of exponential growth for a
deterministic p-adic affine map forces transcendence, even without
a complexity or letter-frequency assumption. -/
theorem AffineOrbit.morphic (H : AffineOrbit p a₁ b₁ d z)
    (hg : Generates σ a code d) (he : Exponential σ a) (hn : ¬ HasPeriodicTail d) :
    Transcendental ℚ (z 0) := by
  intro ha
  by_cases hr : z 0 ∈ Set.range (algebraMap ℚ ℚ_[p])
  · obtain ⟨r,t,u,h⟩ := H.lattice hr hn
    obtain ⟨B,hB,hT⟩ := h.intervals
    obtain ⟨s,W,M,T⟩ := morphic_tiles hg he (B*(B+2))
    obtain ⟨j,hj⟩ := hT T
    exact tiles_impossible h.orbit T (hB.trans (Nat.le_mul_of_pos_right _ (by omega))) hj
  · obtain ⟨L,_,_,v,w,r,t,y,h,hw⟩ := H.conjugate ha hr
    exact escaping_impossible h hw hg he

theorem ResidueMap.morphic (T : ResidueMap p) {e : ℕ → ZMod p}
    (hg : Generates σ a code (digits e)) (he : Exponential σ a) (hn : ¬ HasPeriodicTail (digits e)) :
    Transcendental ℚ (T.inverse e 0 : ℚ_[p]) := by
  rw [← T.realizes e] at hg hn
  exact (T.affine _).morphic hg he hn

/-- Transcendence of the inverse Collatz parity map on nonperiodic
binary codings of exponentially growing substitutions. -/
theorem collatz_morphic {e : ℕ → ZMod 2}
    (hg : Generates σ a code (ResidueMap.digits e)) (he : Exponential σ a)
    (hn : ¬ HasPeriodicTail (ResidueMap.digits e)) :
    Transcendental ℚ (collatz.inverse e 0 : ℚ_[2]) :=
  collatz.morphic hg he hn

end TruthMines.PadicDynamics
