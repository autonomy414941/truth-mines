module

public import TruthMines.Results.Evasiveness10Vertices.Statement.Defs
public import TruthMines.Results.Evasiveness10Vertices.Statement.TwoK5Core
public import TruthMines.Results.Evasiveness10Vertices.Statement.Level1

/-!
# Statements for Ten-Vertex Graph Complex Evasiveness (Fixed-Point Values and Engström Orbits)

Declares all 11 claims (`Claim.*`) covering the orbit correction for Engström's Lemma T4
(`arXiv:math/0512421v1`) and the kernel-checked forced face values for ten-vertex graph complexes.
-/

@[expose] public section

namespace TruthMines.Results.Evasiveness10Vertices

def Claim.tau_moves_circ_two : Prop :=
  circ 2 1 3 = true ∧ tau 1 = 2 ∧ tau 3 = 6 ∧ circ 2 2 6 = false ∧ circ 4 2 6 = true

def Claim.tau_moves_circ_four : Prop :=
  circ 4 2 6 = true ∧ tau 2 = 9 ∧ tau 6 = 7 ∧ circ 4 9 7 = false ∧ circ 2 9 7 = true

def Claim.pentagons_cover : Prop :=
  ∀ a b : Fin 10,
    (pentagonPentagram a b || pentagramPentagon a b) = (circ 2 a b || circ 4 a b) ∧
    (pentagonPentagram a b && pentagramPentagon a b) = false

def Claim.rho_keeps : Prop :=
  ∀ a b : Fin 10,
    (circ 1 (rho a) (rho b) || circ 3 (rho a) (rho b)) = (circ 1 a b || circ 3 a b) ∧
    circ 5 (rho a) (rho b) = circ 5 a b ∧
    pentagonPentagram (rho a) (rho b) = pentagonPentagram a b ∧
    pentagramPentagon (rho a) (rho b) = pentagramPentagon a b

def Claim.tau_keeps : Prop :=
  ∀ a b : Fin 10,
    (circ 1 (tau a) (tau b) || circ 3 (tau a) (tau b)) = (circ 1 a b || circ 3 a b) ∧
    circ 5 (tau a) (tau b) = circ 5 a b ∧
    pentagonPentagram (tau a) (tau b) = pentagonPentagram a b ∧
    pentagramPentagon (tau a) (tau b) = pentagramPentagon a b

def Claim.keeps_circ_one : Prop :=
  ∀ (π σ : Fin 10 → Fin 10), (∀ a, σ (π a) = a) → (∀ a, π (σ a) = a) →
    (∀ a b, circ 2 (π a) (π b) = circ 2 a b) → (∀ a b, circ 5 (π a) (π b) = circ 5 a b) →
    ∀ a b, circ 1 (π a) (π b) = circ 1 a b

def Claim.no_edge_from_circ_one_to_circ_three : Prop :=
  ∀ (π σ : Fin 10 → Fin 10), (∀ a, σ (π a) = a) → (∀ a, π (σ a) = a) →
    (∀ a b, circ 2 (π a) (π b) = circ 2 a b) → (∀ a b, circ 5 (π a) (π b) = circ 5 a b) →
    ∀ a b, circ 1 a b = true → circ 3 (π a) (π b) = false

def Claim.twoK5_face_and_k55_not_face : Prop :=
  ∀ {Δ : Graph → Bool}, GraphComplex Δ →
    (∀ e, e ∈ twoK5Core.states → e.Holds Δ) → Δ twoK5 = true ∧ Δ k55 = false

def Claim.twoK5Core_size : Prop :=
  twoK5Core.states.length = 4 ∧ twoK5Core.covers.length = 7

def Claim.level1_values : Prop :=
  ∀ {Δ : Graph → Bool}, GraphComplex Δ →
    (∀ e, e ∈ level1.states → e.Holds Δ) →
    ∀ p, p ∈ level1Decided → Δ (ofMask p.1) = p.2

def Claim.level1_size : Prop :=
  level1.states.length = 52 ∧ level1.covers.length = 332 ∧
    level1Decided.length = 122 ∧ (level1Decided.filter fun p => p.2).length = 61

end TruthMines.Results.Evasiveness10Vertices
