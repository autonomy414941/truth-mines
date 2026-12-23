module

public import TruthMines.OddTrace.CycleAction
public import TruthMines.OddTrace.Multiplier
public import TruthMines.OddTrace.Point

/-!
# A nonzero two-form transfer on the actual affine schemes

Let P be any polynomial over the rationals. Take the algebraic
closure of the rational function field in two variables. At a generic
parameter, the two incidence operators on algebraic cycles have
transpose product acting on the form by the specified field element.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Affine

open MvPolynomial

variable {k : Type*} [Field k] [CharZero k] {P : Polynomial k} {s σ τ ζ : k}

def value (P : Polynomial k) (s σ : k) : Z P σ →ₗ[ℤ] Forms k :=
  (evaluation _ σ s).comp (extract P s σ)

theorem value_single (x : Surface (P.eval s) σ) :
    value P s σ (single x) = twoForm s x := by
  rw [single,← realize_pt,value,LinearMap.comp_apply,extract_realize,evaluation_pt]

variable [IsAlgClosed k] (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1) (ht : τ^2 = 1)

theorem value_composite (he : σ = -τ) (x : Surface (P.eval s) σ) :
    value P s σ (act P s (link h _ ht hs (-2)) (act P s (link h _ hs ht 2) (single x))) =
      place h (multiplier ℚ) • value P s σ (single x) := by
  rw [value_single,single,← realize_pt,act_realize,act_realize,value,LinearMap.comp_apply,
    extract_realize,transpose_multiplier h hs ht he]

theorem nonzero_image (he : σ = -τ) (x : Surface (P.eval s) σ) (hx : twoForm s x ≠ 0) :
    act P s (link h _ hs ht 2) (single x) ≠ 0 := by
  rw [single,← realize_pt,act_realize]
  intro e
  exact action_ne h hs ht he s x hx (faithful (e.trans (map_zero _).symm))

def polynomial (P : Polynomial ℚ) : Polynomial K := P.map (algebraMap ℚ K)

def genericParameter : K := var K 1

theorem generic_value (P : Polynomial ℚ) :
    (polynomial P).eval genericParameter =
      algebraMap PlaneRing K (P.eval₂ C (X 1)) := by
  rw [polynomial,Polynomial.eval_map,Polynomial.hom_eval₂]
  have hc : (algebraMap PlaneRing K).comp C = algebraMap ℚ K := by
    rw [IsScalarTower.algebraMap_eq ℚ PlaneRing K]
    rfl
  rw [hc]
  rfl

theorem detects (P : Polynomial ℚ) :
    let q := polynomial P
    let s := genericParameter
    let hs : (1 : K)^2 = 1 := one_pow 2
    let ht : (-1 : K)^2 = 1 := by norm_num
    ∃ (ζ : K) (h : IsPrimitiveRoot ζ 5) (x : Surface (q.eval s) 1),
      (prime x).asIdeal.IsMaximal ∧
      value q s 1 (single x) ≠ 0 ∧ act q s (link h _ hs ht 2) (single x) ≠ 0 ∧
      value q s 1 (act q s (link h _ ht hs (-2)) (act q s (link h _ hs ht 2) (single x))) =
        place h (multiplier ℚ) • value q s 1 (single x) ∧
      ∀ y : Surface (q.eval s) (-1),
        act q s (link h _ hs ht 2) (single x) (point y) =
          act q s (link h _ ht hs (-2)) (single y) (point x) := by
  intro q s hs ht
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 5
  have hu : ∃ x : Surface (q.eval s) 1, twoForm s x ≠ 0 := by
    unfold q s
    rw [generic_value]
    exact generic_form_ne hs _
  obtain ⟨x,hx⟩ := hu
  have e : (1 : K) = -(-1 : K) := (neg_neg _).symm
  exact ⟨ζ,h,x,maxIdeal x,by rwa [value_single],nonzero_image h hs ht e x hx,
    value_composite h hs ht e x,fun y =>
      reversed h hs ht (by decide : ¬ (5 : ℤ) ∣ 2*2) x y⟩

end Affine

end Twist

end

end TruthMines.OddTrace
