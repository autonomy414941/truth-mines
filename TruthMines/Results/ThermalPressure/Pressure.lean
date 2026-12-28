module

public import TruthMines.Results.ThermalPressure.Step
public import TruthMines.Results.ThermalPressure.Data
public import TruthMines.Results.ThermalPressure.Transfer
public import TruthMines.Results.ThermalPressure.BandFloor

/-!
# The extensive entropy cost of ordinary magnetic plaquette weight

Iterate local transport a finite number of times to suppress reverse
transitions in the band. Apply the entropy bound on disjoint translates.
The outcome `band_pressure` uses only the original plaquette multiplier.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-!
## Iterating the transfer step on a fixed spectral band
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {L : ℕ} [NeZero L]

/-- Neighborhood of a local insertion after k kinetic steps, including
the last layer of spatial weights. -/
def region (k : ℕ) (s : Finset (Edge L)) : Finset (Edge L) := (shell^[k+1]) s

theorem region_next (k : ℕ) (s : Finset (Edge L)) :
    region (k+1) s = region k (shell s) := Function.iterate_succ_apply ..

theorem interval_band {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ThermalTransfer H) {p : ℕ} (hp : 0 < p) (r q : ℝ) (A : H →L[ℂ] H) :
    intervalMass T p r q A ≤ band T p r A :=
  portion_mono T (fun z => r*T.value z.1 ≤ T.value z.2 ∧ T.value z.2 ≤ q*T.value z.1)
    (Q := fun z => r*T.value z.1 ≤ T.value z.2) (fun _ hz => hz.1) hp A

private theorem expand_step {d b e ε x y m n z : ℝ} {k : ℕ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (he : (1+d+2*d*(d*b)^k)*e = ε) (h1 : x ≤ d*y + e) (h2 : n ≤ b*m + e)
    (h3 : y ≤ e + 2*(d*b)^k*n + d^k*z) :
    x ≤ ε + 2*(d*b)^(k+1)*m + d^(k+1)*z := by
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*(d*b)^k by positivity)
  rw [← he, pow_succ (d*b), pow_succ d]
  linarith [mul_le_mul_of_nonneg_left h3 hd, mul_le_mul_of_nonneg_left h4 hd]

def loss (u q : ℝ) : ℝ := (1+u)*q^2
def growth (u : ℝ) : ℝ := (1+u)^3

set_option maxHeartbeats 750000 in
/-- Forward iteration. The same constants and supports apply simultaneously
to every face, volume and spectral interval with the given upper endpoint. -/
theorem iterate_step {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (q : ℝ) (k n : ℕ) (b : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, ∀ (L : ℕ) [NeZero L] (s : Finset (Edge L)) (X : Op L),
      s.card ≤ n → Inside s X → Tame X b →
      ∃ W : Op L, Inside (region k s) W ∧ ‖W‖ ≤ M ∧
        ∀ p : ℕ, p₀ ≤ p → ∀ r : ℝ,
          let T := transfer 2 (cube L) hβ.le
          intervalMass T p r q (star (dress β X)) ≤
            ε + 2*(loss u q * growth u)^k * thermalSq T p (dress β X) +
              (loss u q)^k * (band T p r (star W) - 2 * thermalSq T p W) := by
  induction k generalizing n b ε with
  | zero =>
    refine ⟨max 1 (dressedCost n β b), le_max_left .., 1, ?_⟩
    intro L inst s X hs hx ht
    refine ⟨dress β X, inside_dress hx _, (tame_dress hs hx ht β).norm_le.trans (le_max_right ..),
      ?_⟩
    intro p hp r
    have h := interval_band (transfer 2 (cube L) hβ.le) hp r q (star (dress β X))
    dsimp only
    rw [pow_zero, pow_zero, mul_one, one_mul]
    linarith
  | succ k ih =>
    let d := loss u q
    let a := growth u
    have hd : 0 ≤ d := by unfold d loss; positivity
    have ha : 0 ≤ a := by unfold a growth; positivity
    let e := ε / (1+d+2*d*(d*a)^k)
    have he' : 0 < e := by unfold e; positivity
    have heq : (1+d+2*d*(d*a)^k)*e = ε := by unfold e; field_simp
    obtain ⟨b',p₁,h₁⟩ := step_estimates hβ hu he' n b
    obtain ⟨M,hM,p₂,h₂⟩ := ih (n*321) b' he'
    refine ⟨M,hM,max p₁ p₂,?_⟩
    intro L inst s X hs hx ht
    obtain ⟨Y,hy,hY,hs₁⟩ := h₁ L s X hs hx ht
    obtain ⟨W,hw,hW,hs₂⟩ := h₂ L (shell s) Y
      ((shell_card s).trans (Nat.mul_le_mul_right _ hs)) hy hY
    rw [region_next]
    refine ⟨W,hw,hW,?_⟩
    intro p hp r
    obtain ⟨hP,hR⟩ := hs₁ p (by omega) r q
    exact expand_step hd ha heq hP hR (hs₂ p (by omega) r)

end

/-!
## A bound on the overlap of expanded plaquette supports
-/

section

variable {L : ℕ} [NeZero L]

private def meet (s t : Finset (Edge L)) : Prop := ∃ e ∈ s, e ∈ t

private theorem shell_swap {s t : Finset (Edge L)} (h : meet (shell s) t) :
    meet s (shell t) := by
  obtain ⟨e,he,he'⟩ := h
  rcases Finset.mem_union.mp he with h|h
  · exact ⟨e,h,Finset.mem_union_left _ he'⟩
  obtain ⟨f,hf,hf'⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i,hi,hi'⟩ := (mem_touched _ _).mp hf
  have ht : f ∈ touched t := (mem_touched _ _).mpr ⟨e,he',hf'⟩
  exact ⟨i,hi,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,ht,hi'⟩)⟩

private theorem iterate_swap (n : ℕ) {s t : Finset (Edge L)}
    (h : meet ((shell^[n]) s) t) : meet s ((shell^[n]) t) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply]
    exact ih (shell_swap h)

private theorem iterate_grows (n : ℕ) (s : Finset (Edge L)) :
    s ⊆ (shell^[n]) s := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans Finset.subset_union_left

private theorem iterate_card (n : ℕ) (s : Finset (Edge L)) :
    ((shell^[n]) s).card ≤ s.card * 321^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact (shell_card _).trans (Nat.mul_le_mul_right _ ih)

/-- All faces whose enlarged supports can meet the given one. -/
def nearby (k : ℕ) (f : Face L) : Finset (Face L) :=
  touched (region k (region k (sides f)))

def neighbors (k : ℕ) : ℕ := 4 * 321^(k+1) * 321^(k+1) * 80

theorem nearby_card (k : ℕ) (f : Face L) : (nearby k f).card ≤ neighbors k := by
  apply (touched_card _).trans
  apply Nat.mul_le_mul_right
  apply (iterate_card (k+1) _).trans
  apply Nat.mul_le_mul_right
  exact (iterate_card (k+1) _).trans (Nat.mul_le_mul_right _ (sides_card f))

theorem nearby_self (k : ℕ) (f : Face L) : f ∈ nearby k f := by
  have h : first f ∈ sides f := by simp [sides]
  exact (mem_touched _ _).mpr ⟨first f, iterate_grows (k+1) _ (iterate_grows (k+1) _ h), h⟩

theorem nearby_disjoint (k : ℕ) {f g : Face L} (h : g ∉ nearby k f) :
    Disjoint (region k (sides f)) (region k (sides g)) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have h0 : meet (region k (sides g)) (region k (sides f)) := ⟨e,he',he⟩
  obtain ⟨i,hi,hi'⟩ := iterate_swap (k+1) h0
  exact h ((mem_touched _ _).mpr ⟨i, hi', hi⟩)

end

/-!
## Summing the entropy estimate over all spatial plaquettes
-/

section

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem packed_cost {k t m : ℕ} {r η M : ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (ht : 0 < t) (hp : t < 2*m) (hr : 0 ≤ r) (he : 0 ≤ η) (hm : 0 < M)
    (W : Face L → Op L) (hw : ∀ f, ‖W f‖ ≤ M) (hs : ∀ f, Inside (region k (sides f)) (W f)) :
    let T := transfer 2 (cube L) hβ
    r^(2*m) * (∑ f, (band T (2*m) r (star (W f)) - 2 * thermalSq T (2*m) (W f) - η)) *
      (M⁻¹^2 * η * M⁻¹^2) ≤ (neighbors k : ℝ) * (2048 * thermalCost T t (2*m)) := by
  let T := transfer 2 (cube L) hβ
  let a := M⁻¹^2 * η * M⁻¹^2
  let u (f : Face L) := band T (2*m) r (star (W f)) - 2 * thermalSq T (2*m) (W f) - η
  let w (f : Face L) := r^(2*m) * u f * a
  let R (f g : Face L) := Disjoint (region k (sides f)) (region k (sides g))
  have hR (f g : Face L) (h : g ∉ nearby k f) : R f g ∧ R g f :=
    ⟨nearby_disjoint k h, (nearby_disjoint k h).symm⟩
  have h (s : Finset (Face L)) (_ : s ⊆ Finset.univ)
      (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) :
      ∑ f ∈ s, w f ≤ 2048 * thermalCost T t (2*m) := by
    simp only [w, ← Finset.sum_mul, ← Finset.mul_sum]
    refine bounded_cost T ht hp hr he hm W hw s fun i hi j hj hij => ?_
    have hd := hc i hi j hj hij
    exact ⟨(hs i).adjoint.commute (hs j).adjoint hd, (hs i).adjoint.commute (hs j) hd⟩
  have hb := packing w (nearby k) (nearby_card k) (nearby_self k) hR Finset.univ h
  simp only [w, ← Finset.sum_mul, ← Finset.mul_sum] at hb
  exact hb

theorem aggregate {ε d : ℝ} (x w : Face L → ℝ)
    (h : ∀ f, x f ≤ ε/3 + d * w f) :
    (∑ f, x f) - ε * L^3 ≤ d * ∑ f, w f := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, face_count,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at ht
  linarith

theorem combine_bounds {r d a D w x y : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (ha : 0 < a)
    (hx : x ≤ d*w) (hw : r*w*a ≤ D*(2048*y)) :
    r*x ≤ d * D * 2048 / a * y := by
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hr) ha.le).trans ?_
  linarith [mul_le_mul_of_nonneg_left hw hd.le]

end

/-!
## Local witnesses for the ordinary magnetic spectral band
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Filter Topology

private theorem select_depth {q ε : ℝ} (hq : 0 < q) (h : q < 1) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∃ k : ℕ, 2 * (loss u q * growth u)^k < ε := by
  have h0 : loss 0 q * growth 0 < 1 := by
    simp only [loss, growth, add_zero, one_mul, one_pow, mul_one]
    nlinarith
  obtain ⟨u,hu,ha⟩ := choose_small (f := fun u => loss u q * growth u)
    (by unfold loss growth; fun_prop) h0
  have hb : 0 ≤ loss u q * growth u := by unfold loss growth; positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb ha).const_mul (2:ℝ)
  rw [mul_zero] at ht
  exact ⟨u,hu,(ht.eventually (gt_mem_nhds he)).exists⟩

/-- The local operators are chosen before the period and the lower
ratio cutoff. The uniform statement uses ordinary plaquettes on the left. -/
theorem local_witness {β q ε : ℝ} (hβ : 0 < β) (hq : 0 < q) (h : q < 1) (he : 0 < ε) :
    ∃ k p₀ : ℕ, ∃ M d η : ℝ, 0 < M ∧ 0 < d ∧ 0 < η ∧
      ∀ (L : ℕ) [NeZero L] (f : Face L),
        ∃ W : Op L, Inside (region k (sides f)) W ∧ ‖W‖ ≤ M ∧
          ∀ p : ℕ, p₀ ≤ p → ∀ r : ℝ,
            let T := transfer 2 (cube L) hβ.le
            intervalMass T p r q (loop f).M ≤
              ε/3 + d * (band T p r (star W) - 2 * thermalSq T p W - η) := by
  have he' : 0 < ε/9 := by positivity
  obtain ⟨u,hu,k,hk⟩ := select_depth hq h he'
  obtain ⟨M,hm,p₀,hs⟩ := iterate_step hβ hu q k 4 8 he'
  let d := loss u q ^ k
  have hd : 0 < d := by unfold d loss; positivity
  let η := ε/9/d
  have heta : d*η = ε/9 := by unfold η; field_simp
  refine ⟨k,max 1 p₀,M,d,η,zero_lt_one.trans_le hm,hd,by unfold η; positivity,?_⟩
  intro L inst f
  obtain ⟨W,hw,hn,ht⟩ := hs L (sides f) (loop f).M (sides_card f)
    (Inside.loop_mem f) (Tame.plaquette f)
  refine ⟨W,hw,hn,?_⟩
  intro p hp r
  let T := transfer 2 (cube L) hβ.le
  have h1 := ht p (by omega) r
  dsimp only at h1 ⊢
  rw [dress_loop, loop_star] at h1
  have h2 : thermalSq T p (loop f).M ≤ 1 :=
    (thermalSq_le T (by omega) _).trans (pow_le_one₀ (norm_nonneg _) (loop_bound _))
  have h3 := mul_le_mul_of_nonneg_left h2
    (by unfold loss growth; positivity : 0 ≤ 2 * (loss u q * growth u)^k)
  unfold d at heta ⊢
  linarith

end

/-!
## An extensive magnetic pressure estimate
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- An extensive pressure bound, simultaneous in the lower ratio r,
the two cylinder periods and the spatial side. -/
theorem band_pressure {β q ε : ℝ} (hβ : 0 < β) (hq : 0 < q) (h : q < 1) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ p₀ : ℕ, ∀ (L : ℕ) [NeZero L] (t m : ℕ),
      0 < t → t < 2*m → p₀ ≤ 2*m → ∀ r : ℝ, 0 ≤ r →
        r^(2*m) * (magneticMass L hβ.le (2*m) r q - ε * L^3) ≤
          C * thermalCost (transfer 2 (cube L) hβ.le) t (2*m) := by
  obtain ⟨k,p₀,M,d,η,hm,hd,hη,hw⟩ := local_witness hβ hq h he
  let a := M⁻¹^2 * η * M⁻¹^2
  have ha : 0 < a := by unfold a; positivity
  have hk : 0 < neighbors k := by unfold neighbors; positivity
  refine ⟨d * (neighbors k : ℝ) * 2048 / a, by positivity, p₀, ?_⟩
  intro L inst t m ht hp hp₀ r hr
  choose W hS hM hB using hw L
  have hx := aggregate (L := L) _ _ (fun f => hB f (2*m) hp₀ r)
  have ht' := packed_cost hβ.le ht hp hr hη.le hm W hM hS
  exact combine_bounds (pow_nonneg hr (2*m)) hd ha hx ht'

end

end TruthMines.ThermalPressure
