module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.MatchingProduct
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.FirstJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalize the polynomial of every single diagonal matching before taking
its coefficient. The only divisions are by the nonzero common spectator value
and by the positive number of spectators. -/

@[expose] public section

open Polynomial BigOperators

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

def presentRows (p : Code) := rows.filter fun i => !(starAt p i)
def absentCols (p : Code) := rows.filter fun j => !(hasCol p j)

noncomputable def A₄ (i : Fin 4) : ℂ := (coreA i : ℂ)
noncomputable def B₅ (j : Fin 5) : ℂ := (bZ j : ℂ)
noncomputable def Y (p : Code) (T : ℂ) : List ℂ :=
  (presentRows p).map (fun i => A₄ i+B₅ (p i)) ++
  (absentCols p).map (fun j => T+B₅ j.castSucc)

noncomputable def H (p : Code) (c T : ℂ) (i : Fin 4) : J :=
  if starAt p i then (1+(A₄ i-T)/c,1) else (1,0)

noncomputable def Yjet (p : Code) (T : ℂ) : J :=
  jet cOps ((Y p T).map fun y => (y,1))

noncomputable def Djet (p : Code) (c T : ℂ) : J :=
  jet cOps (rows.map (H p c T))

noncomputable def model (p : Code) (q : ℕ) (c T : ℂ) : ℂ :=
  let y := Yjet p T
  let d := Djet p c T
  (c₀ : ℂ)*y.2*d.1 + y.1*((q : ℂ)-(countStar p : ℂ))*d.1/(q : ℂ) + y.1*d.2/(q : ℂ)

noncomputable def rawA {q : ℕ} (T : ℂ) : Ix q → ℂ := Sum.elim A₄ (fun _ => T)
noncomputable def rawB {q : ℕ} (c T : ℂ) : Ix q → ℂ :=
  Sum.elim (fun j => B₅ j.castSucc) (fun _ => c-T)

private theorem rowProduct {M : Type*} [CommMonoid M] (f : Fin 4 → M) :
    (∏ i, f i) = (rows.map f).prod := by
  have hh := filter_product (M := M) (fun _ => true) f
  simpa using hh

private theorem countPowers {M : Type*} [CommMonoid M] (p : Code) (s : M) :
    (∏ i, if starAt p i then s else 1) = s^countStar p := by
  rw [filter_product]
  simp [countStar]

private theorem raw_factors {q : ℕ} (σ : Equiv.Perm (Ix q)) (T c : ℂ) :
    let p := matchCode σ
    let marks (i : Fin 4) : ℂ[X] := if starAt p i then X+C (A₄ i+(c-T)) else 1
    (-(Matrix.diagonal fun i => rawA T i + rawB c T (σ i))).charpoly =
      rootProd (Y p T) * (∏ i, marks i) * (X+C c)^extraCount σ := by
  dsimp only
  rw [show (-(Matrix.diagonal fun i => rawA T i + rawB c T (σ i))).charpoly = _ from
    matched_poly σ A₄ B₅ T c]
  let p := matchCode σ
  have split (i : Fin 4) :
      X+C (A₄ i + (if p i = 4 then c-T else B₅ (p i))) =
        (if !starAt p i then X+C (A₄ i+B₅ (p i)) else 1) *
        (if starAt p i then X+C (A₄ i+(c-T)) else 1) := by
    by_cases h : p i = 4 <;> simp [starAt,h]
  change (∏ i, (X+C (A₄ i+(if p i = 4 then c-T else B₅ (p i))))) * _ = _
  simp_rw [split]
  rw [Finset.prod_mul_distrib,filter_product]
  simp [Y,rootProd,presentRows,absentCols,List.map_map,Function.comp_def,p,mul_assoc,mul_comm]

private theorem scalar_mark (p : Code) {c : ℂ} (hc : c ≠ 0) (T : ℂ) (i : Fin 4) :
    (if starAt p i then X+C (A₄ i+(c-T)) else 1) =
      (if starAt p i then C c else 1) *
        affine ((H p c T i).1,c⁻¹*(H p c T i).2) := by
  by_cases hi : starAt p i
  · have hvalue : c*(1+(A₄ i-T)/c) = A₄ i+(c-T) := by field_simp; ring
    simp only [hi,ite_true,H,affine,mul_one]
    rw [mul_add,← mul_assoc,← map_mul,← map_mul,hvalue,mul_inv_cancel₀ hc]
    simp [add_comm]
  · simp [hi,H,affine]

theorem normalized_vertex_poly {q : ℕ} (σ : Equiv.Perm (Ix q)) {c : ℂ}
    (hc : c ≠ 0) (T : ℂ) :
    let p := matchCode σ
    let d := (rows.map (H p c T)).map fun h => (h.1,c⁻¹*h.2)
    (-(Matrix.diagonal fun i => rawA T i + rawB c T (σ i))).charpoly =
      C (c^q) * (rootProd (Y p T) * affineProd d * (1+C c⁻¹*X)^extraCount σ) := by
  dsimp only
  rw [raw_factors]
  let p := matchCode σ
  dsimp only
  simp_rw [scalar_mark (matchCode σ) hc T]
  rw [Finset.prod_mul_distrib,countPowers,rowProduct]
  have lin : X+C c = C c * (1+C c⁻¹*X) := by
    rw [mul_add,← mul_assoc,← map_mul,mul_inv_cancel₀ hc]
    simp [add_comm]
  have hpow : (C c)^countStar (matchCode σ) * (C c)^extraCount σ = C (c^q) := by
    rw [← pow_add,count_partition,map_pow]
  rw [lin,mul_pow,← hpow]
  simp only [affineProd,List.map_map,Function.comp_def]
  ac_rfl

theorem normalized_vertex {q : ℕ} (hq : 0 < q) (σ : Equiv.Perm (Ix q))
    {c : ℂ} (hc : c ≠ 0) (hcq : c = (q : ℂ)*(c₀ : ℂ)) (T : ℂ) :
    (c₀ : ℂ)/c^q * nearLast (Matrix.diagonal fun i => rawA T i + rawB c T (σ i)) =
      model (matchCode σ) q c T := by
  let p := matchCode σ
  let ys := (Y p T).map fun y => (y,(1:ℂ))
  let ds := rows.map (H p c T)
  have y₀ := first_jet₀ ys
  have y₁ := first_jet₁ ys
  simp only [ys,affine_roots] at y₀ y₁
  have d₀ := first_jet₀ (ds.map fun h => (h.1,c⁻¹*h.2))
  have d₁ := first_jet₁ (ds.map fun h => (h.1,c⁻¹*h.2))
  rw [jet_slopes] at d₀ d₁
  have pp := unit_power_coeff c⁻¹ (extraCount σ)
  have hp : (extraCount σ : ℂ) = (q : ℂ)-(countStar p : ℂ) := by
    have Hq : (countStar p : ℂ) + (extraCount σ : ℂ) = (q : ℂ) := by exact_mod_cast count_partition σ
    linear_combination Hq
  rw [nearLast, normalized_vertex_poly σ hc T,Polynomial.coeff_C_mul]
  change (c₀ : ℂ)/c^q * (c^q * ((rootProd (Y p T) * affineProd _ * _) : ℂ[X]).coeff 1) = _
  rw [Polynomial.mul_coeff_one,Polynomial.mul_coeff_zero,Polynomial.mul_coeff_one,
    y₀,y₁,d₀,d₁,pp.1,pp.2,hp]
  dsimp only [model,Yjet,Djet,ys,ds]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [hc,hq']
  rw [hcq]
  ring

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
