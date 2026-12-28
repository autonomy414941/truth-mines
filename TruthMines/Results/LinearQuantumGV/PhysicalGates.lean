module
public import TruthMines.Results.LinearQuantumGV.GateAlgebra
public import Mathlib.Tactic.NoncommRing
public import TruthMines.Results.UnboundedAncillaMagicHamiltonians.SymplecticStabilizerSlices

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix TruthMines.Core TruthMines.Results.UnboundedAncillaMagicHamiltonians

theorem pauliIndex_eq (x z : Bit) : pauliIndex x z = sympPairToPauli (x,z) := rfl

theorem pauliIndex_x {n : ℕ} (p : PauliLabel n) :
    pauliXVec (fun i => pauliIndex (p.1 i) (p.2 i)) = p.1 := by
  funext i
  rw [pauliXVec,pauliIndex_eq,sympPairToPauli_right_inv]

theorem pauliIndex_z {n : ℕ} (p : PauliLabel n) :
    pauliZVec (fun i => pauliIndex (p.1 i) (p.2 i)) = p.2 := by
  funext i
  rw [pauliZVec,pauliIndex_eq,sympPairToPauli_right_inv]

/-- The existing actual tensor-product embedding has the explicit local-gate
matrix entries in the circuit specification. -/
theorem embedSingleGate_entry {n : ℕ} (i : Fin n)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (x y : QubitBasis n) :
    embedSingleGate i U x y =
      if ∀ j : Fin n, j ≠ i → x j = y j then
        U (bitToFin2 (x i)) (bitToFin2 (y i)) else 0 := by
  classical
  rw [embedSingleGate,Matrix.of_apply]
  by_cases h : ∀ j : Fin n, j ≠ i → x j = y j
  · rw [if_pos h,Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.one_apply,hj,h j hj]
    · simp
  · push Not at h
    obtain ⟨j,hji,hxy⟩ := h
    rw [if_neg (fun h => hxy (h j hji))]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by
      simp [hji,Matrix.one_apply,show bitToFin2 (x j) ≠ bitToFin2 (y j)
        from fun he => hxy (equivBitFin2.injective he)])

theorem Gate.h_matrix_eq {n : ℕ} (i : Fin n) :
    (Gate.h i : Gate n).matrix = embedSingleGate i singleQubitH := by
  ext x y
  rw [embedSingleGate_entry]
  rfl

theorem Gate.s_matrix_eq {n : ℕ} (i : Fin n) :
    (Gate.s i : Gate n).matrix = embedSingleGate i singleQubitS := by
  ext x y
  rw [embedSingleGate_entry]
  change (if x=y then (if y i then Complex.I else 1) else 0) = _
  by_cases hxy : x = y
  · subst y
    cases hx : x i <;> simp [singleQubitS,bitToFin2,hx]
  · by_cases h : ∀ j : Fin n, j ≠ i → x j = y j
    · have hne : x i ≠ y i := by
        intro he
        apply hxy
        funext j
        by_cases hj : j=i
        · simpa [hj] using he
        · exact h j hj
      rw [if_neg hxy,if_pos h]
      cases hx : x i <;> cases hy : y i <;>
        simp_all [singleQubitS,bitToFin2]
    · simp [hxy,h]

/-- Actual elementary linear map induced by CNOT on computational bits. -/
def cnotLinear {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Word n ≃ₗ[Bit] Word n where
  toFun x := Function.update x j (x j + x i)
  invFun x := Function.update x j (x j + x i)
  left_inv x := by
    funext k
    by_cases h : k=j
    · subst k
      simp [hij,bit_add_add_cancel]
    · simp [h]
  right_inv x := by
    funext k
    by_cases h : k=j
    · subst k
      simp [hij,bit_add_add_cancel]
    · simp [h]
  map_add' x y := by
    funext k
    by_cases h : k=j <;> simp [h,Pi.add_apply,add_comm,add_left_comm,add_assoc]
  map_smul' a x := by
    funext k
    by_cases h : k=j <;> simp [h,Pi.smul_apply,smul_eq_mul,mul_add]

theorem Gate.cnot_matrix_eq {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (Gate.cnot i j hij).matrix = linearPermUnitary (cnotLinear i j hij) := by
  ext x y
  change (if x = Function.update y j (Bool.xor (y i) (y j)) then (1 : ℂ) else 0) =
    (if qubitEquivZMod2 n x = cnotLinear i j hij (qubitEquivZMod2 n y) then 1 else 0)
  have hmap : qubitEquivZMod2 n (Function.update y j (Bool.xor (y i) (y j))) =
      cnotLinear i j hij (qubitEquivZMod2 n y) := by
    funext k
    by_cases hk : k=j
    · subst k
      cases h1 : y i <;> cases h2 : y j <;>
        simp [qubitEquivZMod2,cnotLinear,bitEquivZMod2,h1,h2,bit_add_self]
    · simp [qubitEquivZMod2,cnotLinear,hk]
  by_cases h : x = Function.update y j (Bool.xor (y i) (y j))
  · have hc := (congrArg (qubitEquivZMod2 n) h).trans hmap
    simp [h,hmap]
  · have hc : qubitEquivZMod2 n x ≠ cnotLinear i j hij (qubitEquivZMod2 n y) :=
      fun e => h ((qubitEquivZMod2 n).injective (e.trans hmap.symm))
    simp [h,hc]

theorem cnot_dual {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : Word n) :
    dualInvZMod2 (cnotLinear i j hij) z = Function.update z i (z i+z j) := by
  funext k
  unfold dualInvZMod2
  have hu : (cnotLinear i j hij).symm (Pi.single k 1) =
      Pi.single k 1 + Pi.single j (if k=i then 1 else 0) := by
    funext a
    by_cases ha : a=j
    · subst a
      simp [cnotLinear,Pi.single_apply,Pi.add_apply,eq_comm]
    · simp [cnotLinear,ha,Pi.single_apply,Pi.add_apply]
  rw [hu]
  change dotProduct z (Pi.single k 1 + Pi.single j (if k=i then 1 else 0)) = _
  rw [dotProduct_add,dotProduct_single,dotProduct_single]
  by_cases hk : k=i
  · subst k
    simp
  · simp [hk]

theorem Gate.matrix_unitary {n : ℕ} (g : Gate n) :
    g.matrix ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := by
  cases g with
  | h i =>
    rw [Gate.h_matrix_eq]
    exact (isCliffordUnitary_embedSingleH i).1
  | s i =>
    rw [Gate.s_matrix_eq]
    exact (isCliffordUnitary_embedSingleS i).1
  | cnot i j hij =>
    rw [Gate.cnot_matrix_eq]
    exact linearPermUnitary_mem_unitaryGroup _

theorem Gate.matrix_conj_label {n : ℕ} (g : Gate n) (p : PauliLabel n) :
    ∃ s : Bool, g.matrix * pauliMatrixOfLabel p * g.matrixᴴ =
      (if s then (-1 : ℂ) else 1) • pauliMatrixOfLabel (g.act p) := by
  rcases p with ⟨x,z⟩
  let p : Fin n → Fin 4 := fun i => pauliIndex (x i) (z i)
  cases g with
  | h i =>
    rw [Gate.h_matrix_eq]
    refine ⟨decide (p i = 2),?_⟩
    have h := embedSingleH_conj_pauliString_explicit i p
    have heq : Function.update p i
        (if p i=0 then 0 else if p i=1 then 3 else if p i=2 then 2 else 1) =
        (fun j => pauliIndex (Function.update x i (z i) j) (Function.update z i (x i) j)) := by
      funext j
      by_cases hj : j=i
      · subst j
        rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (z i) with hz | hz <;>
          simp [p,pauliIndex,hx,hz]
      · simp [p,hj]
    rw [heq] at h
    simpa [pauliMatrixOfLabel,Gate.act,p] using h
  | s i =>
    rw [Gate.s_matrix_eq]
    refine ⟨decide (p i = 2),?_⟩
    have h := embedSingleS_conj_pauliString_explicit i p
    have heq : Function.update p i
        (if p i=0 then 0 else if p i=1 then 2 else if p i=2 then 1 else 3) =
        (fun j => pauliIndex (x j) (Function.update z i (z i+x i) j)) := by
      funext j
      by_cases hj : j=i
      · subst j
        rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (z i) with hz | hz <;>
          simp [p,pauliIndex,hx,hz,bit_add_self]
      · simp [p,hj]
    rw [heq] at h
    simpa [pauliMatrixOfLabel,Gate.act,p] using h
  | cnot i j hij =>
    rw [Gate.cnot_matrix_eq]
    obtain ⟨s,h⟩ := linearPermUnitary_conj_pauliString (cnotLinear i j hij) p
    have hx : pauliXVec p = x := pauliIndex_x (x,z)
    have hz : pauliZVec p = z := pauliIndex_z (x,z)
    rw [hx,hz,cnot_dual] at h
    exact ⟨s, by simpa [pauliMatrixOfLabel,Gate.act,cnotLinear,pauliIndex_eq,p] using h⟩

noncomputable def gateListMatrix {n : ℕ} (G : List (Gate n)) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  (G.map Gate.matrix).reverse.prod

theorem gateListMatrix_cons {n : ℕ} (g : Gate n) (G : List (Gate n)) :
    gateListMatrix (g::G) = gateListMatrix G * g.matrix := by
  simp [gateListMatrix,List.reverse_cons,List.prod_append]

theorem gateListMatrix_eq_foldl {n : ℕ} (G : List (Gate n))
    (M : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    G.foldl (fun M g => g.matrix*M) M = gateListMatrix G*M := by
  induction G generalizing M with
  | nil => simp [gateListMatrix]
  | cons g G ih => simp [gateListMatrix_cons,ih,Matrix.mul_assoc]

theorem gateListMatrix_unitary {n : ℕ} (G : List (Gate n)) :
    gateListMatrix G ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := by
  induction G with
  | nil => simpa [gateListMatrix] using (one_mem (Matrix.unitaryGroup (QubitBasis n) ℂ))
  | cons g G ih => rw [gateListMatrix_cons]; exact mul_mem ih g.matrix_unitary

theorem gateListMatrix_conj {n : ℕ} (G : List (Gate n)) (p : PauliLabel n) :
    ∃ s : Bool, gateListMatrix G * pauliMatrixOfLabel p * (gateListMatrix G)ᴴ =
      (if s then (-1 : ℂ) else 1) • pauliMatrixOfLabel (runGateList G p) := by
  induction G generalizing p with
  | nil => exact ⟨false, by simp [gateListMatrix,runGateList_nil]⟩
  | cons g G ih =>
    obtain ⟨b,hb⟩ := g.matrix_conj_label p
    obtain ⟨c,hc⟩ := ih (g.act p)
    refine ⟨Bool.xor b c,?_⟩
    rw [gateListMatrix_cons,Matrix.conjTranspose_mul,runGateList_cons]
    calc
      _ = gateListMatrix G * (g.matrix * pauliMatrixOfLabel p * g.matrixᴴ) *
            (gateListMatrix G)ᴴ := by noncomm_ring
      _ = _ := by
        rw [hb,Matrix.mul_smul,Matrix.smul_mul,hc,smul_smul]
        cases b <;> cases c <;> simp

theorem architecture_physically_realized {n s : ℕ} (A : Architecture n s) :
    PhysicallyRealized A := by
  intro seed
  have h : runMatrix A seed = gateListMatrix (enactedGates A seed) := by
    simp [runMatrix,gateListMatrix_eq_foldl]
  rw [h]
  exact ⟨gateListMatrix_unitary _,gateListMatrix_conj _⟩

end TruthMines.Results.LinearQuantumGV
