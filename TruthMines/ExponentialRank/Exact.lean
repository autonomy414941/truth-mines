import TruthMines.SharpBias.Descent

/-! Homogeneous elimination by descent on coordinate hyperplanes. At each step
the degree of a cycle drops by at most the degree of the equations minus one. -/

namespace TruthMines.ExponentialRank
open SharpBias MvPolynomial Finset Matrix
noncomputable section

variable {K σ : Type*} [Field K] [DecidableEq σ] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev weight (s : Finset σ) := wt s ∅

structure System (s : Finset σ) (d : ℕ) (D : Matrix ι ι (Poly σ K)) : Prop where
  sq : D * D = 0
  deg : ∀ i j, IsWeightedHomogeneous (weight s) (D i j) (d+1, 0)
  null : ∀ i ∈ s, ∃ n : ℕ, Contracts D (X i ^ n)

variable {s : Finset σ} {d : ℕ} {D : Matrix ι ι (Poly σ K)} {v : ι → Poly σ K}

private theorem agree (i : σ) : ∀ l, l ≠ i → weight s l = weight (insert i s) l := by
  intro l hl
  simp [weight, wt, hl]

theorem System.restrict {i : σ} (hd : System (insert i s) d D) (hi : i ∉ s) :
    System s d (D.map (kill i)) := by
  refine ⟨?_, fun j l => kill_hom (agree i) (hd.deg j l), ?_⟩
  · rw [← Matrix.map_mul, hd.sq]
    ext
    simp
  intro j hj
  obtain ⟨n, E, hE⟩ := hd.null j (mem_insert_of_mem hj)
  have he := congrArg (RingHom.mapMatrix (m := ι) (kill i)) hE
  rw [map_add, map_mul, map_mul] at he
  refine ⟨n, E.map (kill i), he.trans ?_⟩
  have hji : j ≠ i := by rintro rfl; contradiction
  ext a b
  by_cases hab : a = b <;> simp [RingHom.mapMatrix_apply, hji, hab]

theorem System.exact (hd : System s d D) {a : ℕ} (ha : d * #s < a)
    (hv : Pure (weight s) (a,0) v) (hz : D *ᵥ v = 0) : Boundary D v := by
  induction s using Finset.induction_on generalizing D v a with
  | empty =>
    have h := hv.zero_of_unused (AddMonoidHom.fst ℕ ℕ) (by simp [weight, wt])
      (show a ≠ 0 by omega)
    exact ⟨0, by simp [h]⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.mul_succ] at ha
    obtain ⟨n, hn⟩ := hd.null i (mem_insert_self ..)
    have hb : Boundary D ((X i : Poly σ K) ^ n • v) := hn.solve hz
    clear hn
    induction n with
    | zero => simpa using hb
    | succ n rec =>
      rw [pow_succ', mul_smul] at hb
      have he : weight (insert i s) i + (n • weight (insert i s) i + (a,0)) =
          ((d+1,0) : Deg) + (n + a - d,0) := by
        ext <;> simp [weight, wt]
        omega
      have ht := (hv.coord i n).times (isWeightedHomogeneous_X K _ i)
      rw [he] at ht
      obtain ⟨u, hu, huz⟩ := pure_preimage hd.deg ht hb
      have hc : D.map (kill i) *ᵥ (kill i ∘ u) = 0 := by
        funext j
        rw [← RingHom.map_mulVec, huz]
        simp
      have hp : Pure (weight s) (n+a-d,0) (kill i ∘ u) :=
        fun j => kill_hom (agree i) (hu j)
      have hh := ih (hd.restrict hi) (by omega) hp hc
      apply rec
      simpa using lift_boundary hd.sq huz (p := 1) (by simpa using hh)

end
end TruthMines.ExponentialRank
