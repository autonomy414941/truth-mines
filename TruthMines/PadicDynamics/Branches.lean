module

public import TruthMines.PadicDynamics.Rationality
public import TruthMines.BetaExpansions.Dynamics

/-!
# Affine dynamics on the p-adic integers

The forward branch at symbol j is z ↦ (aⱼz + bⱼ)/p. Only the
visited branches matter. We first treat states outside ℚ by taking
a second embedding above p, then put all rational states on one
integer lattice by clearing the denominator of the initial state.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith BetaExpansions Real

/-- An orbit staying in the p-adic unit ball. The symbol is a
function of the current state along this orbit. -/
structure AffineOrbit (p : ℕ) [Fact p.Prime] (a b : ℤ → ℤ)
    (d : ℕ → ℤ) (z : ℕ → ℚ_[p]) : Prop where
  finite : (Set.range d).Finite
  step : ∀ i, (p : ℚ_[p]) * z (i+1) = a (d i) * z i + b (d i)
  unit : ∀ i, ‖z i‖ ≤ 1
  coprime : ∀ i, IsCoprime (a (d i)) (p : ℤ)
  det : ∀ i j, z i = z j → d i = d j

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ → ℤ}
  {d : ℕ → ℤ} {z : ℕ → ℚ_[p]}

def primePlace (p : ℕ) [Fact p.Prime] : Place ℚ :=
  .fin (PPlace.ofHom p (algebraMap ℚ ℚ_[p])).val

theorem at_prime (q : ℚ) : (primePlace p).abv q = ‖(q : ℚ_[p])‖ :=
  PPlace.abv_ofHom p (algebraMap ℚ ℚ_[p]) q

def realPlace : Place ℚ := .inf (.mk (algebraMap ℚ ℂ))

theorem at_real (u : ℤ) : realPlace.abv (u : ℚ) = ‖u‖ := by
  change ‖algebraMap ℚ ℂ (u : ℚ)‖ = _
  rw [map_intCast, ← Complex.ofReal_intCast, Complex.norm_real, Int.norm_cast_real]

def slope (p : ℕ) (a : ℤ → ℤ) (j : ℤ) : ℚ := p / (a j : ℚ)
def offset (a b : ℤ → ℤ) (j : ℤ) : ℚ := -(b j : ℚ) / (a j : ℚ)

namespace AffineOrbit

theorem slope_norm (h : AffineOrbit p a b d z) (i : ℕ) :
    ‖(slope p a (d i) : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  simp only [slope,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,norm_div,
    Padic.norm_intCast_eq_one_iff.mpr (h.coprime i),Padic.norm_p,div_one]

theorem slope_ne (h : AffineOrbit p a b d z) (i : ℕ) : slope p a (d i) ≠ 0 := by
  have hp0 : 0 < p := hp.out.pos
  have he := h.slope_norm i
  intro hz
  rw [hz,Rat.cast_zero,norm_zero] at he
  exact (by positivity : 0 < (p : ℝ)⁻¹).ne he

theorem inverse (h : AffineOrbit p a b d z) (i : ℕ) :
    z i = (offset a b (d i) : ℚ_[p]) + (slope p a (d i) : ℚ_[p]) * z (i+1) := by
  have hu : ‖(a (d i) : ℚ_[p])‖ = 1 := Padic.norm_intCast_eq_one_iff.mpr (h.coprime i)
  have hn := norm_pos_iff.mp (by rw [hu]; norm_num : 0 < ‖(a (d i) : ℚ_[p])‖)
  simp only [offset,slope,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
  field_simp
  linear_combination -(h.step i)

theorem conjugate (h : AffineOrbit p a b d z)
    (ha : IsAlgebraic ℚ (z 0)) (hr : z 0 ∉ Set.range (algebraMap ℚ ℚ_[p])) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (v w : Place K) (r t : ℤ → K) (y : ℕ → K),
      Orbit v r t d y ∧ Escaping w y := by
  let σ := algebraMap ℚ_[p] (PadicAlgCl p)
  let c : Option Nat.Primes := some ⟨p,hp.out⟩
  have he : Coding c (slope p a) (offset a b) d (σ ∘ z) := by
    refine ⟨h.finite,fun i => ?_,fun i => ?_,h.slope_ne, log p, ?_,fun i => ?_⟩
    · change σ (z i) = algebraMap ℚ (PadicAlgCl p) _ + algebraMap ℚ (PadicAlgCl p) _ * σ _
      rw [h.inverse i, map_add,map_mul]
      rw [map_ratCast,map_ratCast]; rfl
    · change ‖algebraMap ℚ_[p] (PadicAlgCl p) (z i)‖ ≤ 1
      rw [norm_algebraMap']; exact h.unit i
    · exact log_pos (by exact_mod_cast hp.out.one_lt)
    · change ‖algebraMap ℚ (PadicAlgCl p) _‖ ≤ _
      rw [← σ.map_rat_algebraMap, exp_neg, exp_log (by exact_mod_cast hp.out.pos : 0 < (p : ℝ))]
      change ‖algebraMap ℚ_[p] (PadicAlgCl p) (slope p a (d i) : ℚ_[p])‖ ≤ _
      rw [norm_algebraMap', h.slope_norm]
  apply he.lift (ha.algHom σ.toRatAlgHom)
  rintro ⟨q,hq⟩
  exact hr ⟨q, σ.injective ((σ.map_rat_algebraMap q).trans hq)⟩

theorem injective (h : AffineOrbit p a b d z) (hn : ¬ HasPeriodicTail d) :
    Function.Injective z := by
  suffices hs : ∀ i j, i < j → z i ≠ z j by
    intro i j he
    exact (lt_trichotomy i j).elim (fun hl => (hs _ _ hl he).elim)
      (fun h => h.elim id fun hl => (hs _ _ hl he.symm).elim)
  intro i j hij he
  have he' (k : ℕ) : z (i+k) = z (j+k) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)
      rw [← Nat.add_assoc,← Nat.add_assoc,h.step,h.step,h.det _ _ ih,ih]
  apply hn
  refine ⟨i,j-i,Nat.sub_pos_of_lt hij,fun k => ?_⟩
  change d (i+(k+(j-i))) = d (i+k)
  rw [show i+(k+(j-i)) = j+k by omega]
  exact (h.det _ _ (he' k)).symm

end AffineOrbit
end TruthMines.PadicDynamics
