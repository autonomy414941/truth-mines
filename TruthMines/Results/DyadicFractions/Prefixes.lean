module

public import TruthMines.Results.DyadicFractions.StableProfile
public import TruthMines.Results.GeometricFractions.Independence
public import TruthMines.Results.SparseFractions.Approximation
public import TruthMines.Results.SparseFractions.Freedom
public import TruthMines.Results.SparseFractions.Homogeneous

/-!
# Exact vanishing on infinitely many quadratic prefixes

Use the single coefficient visible in every stable profile. Its
vanishing says precisely that the original homogeneous form vanishes
on the prefixes completed by the background eigenline.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.GeometricFractions TruthMines.SparseFractions
open TruthMines.Core.NumberTheory.ContinuedFractions MvPolynomial

variable {a : ℤ} {I K : Type} [Field K] [Fintype I] {u : ℕ → ℕ} {d : I → ℕ → ℤ}

private theorem form_origin (P : MvPolynomial I K) (G : I → Mat K) (hg : ∀ i, G i 0 0 ≠ 0) :
    form P (assembled P.totalDegree G) =
      (pull (fun _ => P.totalDegree) (toFrame ∘ G) P).coeff 0 := by
  let v (i : I) := G i 1 0 / G i 0 0
  have he (i : I) : ((toFrame (G i)).map (RingHom.id K)).low 0 * v i =
      ((toFrame (G i)).map (RingHom.id K)).high 0 := by
    simp [Frame.low,Frame.high,Frame.map,toFrame,v]
    rw [mul_comm,div_mul_cancel₀ _ (hg i)]
  have hb : InBox (fun _ => P.totalDegree) P := P.degreeOf_le_totalDegree
  have hv := eval_pull (RingHom.id K) (toFrame ∘ G) (0 : I → K) v he hb
  rw [eval₂Hom_zero_apply,RingHom.id_apply] at hv
  rw [form_apply P G hg,mul_comm]
  change _ = constantCoeff _
  rw [hv]
  simp only [Function.comp_apply,Frame.low,Frame.map,toFrame,Pi.zero_apply,mul_zero,
    add_zero,RingHom.id_apply]
  rfl

variable [CharZero K] {r : Root a K}

private theorem lift_origin (hr : Generated r) {b : Pattern I K} (hs : StableRows r.σ b.t)
    (w : Window r.σ b) {U : ℕ → ℝ} (hu : UnitScale r (w.z 0) U)
    {A : ℕ → I → Frame K} {v : I → ℝ} (ht : Transport w U A v)
    (P : MvPolynomial I K) (hp : eval₂Hom r.σ v P = 0) :
    ∀ᶠ n in atTop, (pull (fun _ => P.totalDegree) (A n) P).coeff 0 = 0 := by
  let l (_ : I) := P.totalDegree
  let c (n : ℕ) (s : Index l) := (pull l (A n) P).coeff s.exp
  have hc : w.Relation c := w.pull_relation ht (d := l) P.degreeOf_le_totalDegree hp
  obtain ⟨B,hB⟩ := Moderate.uniform (F := c) hu.ge (fun s =>
    moderate_pull hr hu.ge ht.growth l P s.exp)
  exact w.lift_at hr hs.nonneg hu hc hB (origin l) (hs.visible l)

theorem on_prefixes (hr : Generated r) (hu : Geometric u)
    (hd : ∀ i, Sparse u a (d i)) (hl : ∀ n i, a ≤ d i (u n))
    (P : MvPolynomial I K) (hp : eval₂Hom r.σ (fun i => value (d i)) P = 0) :
    ∃ᶠ n in atTop, form P (r.records u d Prod.fst n) = 0 := by
  obtain ⟨s,hs⟩ := stable_exists r hu hd hl
  have he (i : I) : ∃ y, Expansion (d i) y := by
    obtain ⟨_,hb⟩ := (hd i).bounded
    exact hb.exists_expansion
  choose y hy using he
  have hz := lift_origin hr hs (s.window r hu.spaced hd hy)
    (UnitScale.powers r (fun n => gap u (s.p n))) (s.transport r hr hu.spaced hd hy) P hp
  apply s.tends.frequently
  apply Eventually.frequently
  filter_upwards [hz] with n hn
  let G (i : I) := r.state (d i) (u (s.p n)+1)
  have hg (i : I) : G i 0 0 ≠ 0 := by
    obtain ⟨_,h⟩ := (hd i).bounded
    exact r.denom_ne h _
  exact (form_origin P G hg).trans hn

end TruthMines.DyadicFractions
