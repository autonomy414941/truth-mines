module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.PrimeSelection

/-! # The full Γ₀(N) transformation law from Weil's primitive twist hypotheses -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open HeckeConverse

theorem real_entries (γ : SL(2,ℤ)) : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).val =
    !![(γ 0 0 : ℝ),(γ 0 1 : ℝ);(γ 1 0 : ℝ),(γ 1 1 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem central_sign (k : ℕ) (f : ℍ → ℂ) :
    f ∣[(k : ℤ)] (-1 : SL(2,ℤ)) = (-1 : ℂ)^k • f := by
  funext z
  rw [ModularForm.SL_slash_apply]
  have hd : denom (-1 : SL(2,ℤ)) z = -1 := by
    change (algebraMap ℤ ℝ ((-1 : SL(2,ℤ)) 1 0) : ℂ) * (z : ℂ) +
      (algebraMap ℤ ℝ ((-1 : SL(2,ℤ)) 1 1) : ℂ) = -1
    simp [Matrix.SpecialLinearGroup.coe_neg]
  rw [hd]
  simp [← inv_pow, mul_comm]

private theorem upper_triangular {N k : ℕ} (χ : DirichletCharacter ℂ N)
    (hpar : χ (-1) = (-1 : ℂ)^k) (a : ℕ → ℂ) (γ : SL(2,ℤ)) (hc : γ 1 0=0) :
    fourier a ∣[(k : ℤ)] γ = χ (γ 1 1 : ZMod N) • fourier a := by
  have e := γ.property
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at e
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp e with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hr : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = translation (γ 0 1) := by
      apply Subtype.ext; rw [real_entries,hx,hy,hc]; norm_num [translation]
    change fourier a ∣[(k : ℤ)] (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toGL = _
    rw [hr, fourier_int_period, hy]; simp
  · let Z := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (-1 : SL(2,ℤ))
    have hr : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = Z * translation (-(γ 0 1 : ℝ)) := by
      have hZ : Z.val = !![(-1 : ℝ),0;0,-1] := by
        rw [show Z.val = _ from real_entries (-1 : SL(2,ℤ))]
        simp [Matrix.SpecialLinearGroup.coe_neg]
      apply Subtype.ext; rw [real_entries,hx,hy,hc,Matrix.SpecialLinearGroup.coe_mul,hZ]
      change !![((-1 : ℤ) : ℝ),(γ 0 1 : ℝ);((0 : ℤ) : ℝ),((-1 : ℤ) : ℝ)] =
        (!![-1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1,-(γ 0 1 : ℝ);0,1]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have hZ : fourier a ∣[(k : ℤ)] Z.toGL = (-1 : ℂ)^k • fourier a := central_sign k _
    change fourier a ∣[(k : ℤ)] (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toGL = _
    rw [hr,map_mul,SlashAction.slash_mul,hZ,ModularForm.smul_slash, hy, Int.cast_neg, Int.cast_one,
      hpar, ← Int.cast_neg, fourier_int_period]
    simp [UpperHalfPlane.σ]

/-- The Γ₀(N) nebentypus law for the first series at arbitrary level and with
an arbitrary positive excluded integer. -/
theorem first_nebentypus {M N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {a b : ℕ → ℂ} (hM : 0 < M) (hk : 0 < k) (hpar : χ (-1) = (-1 : ℂ)^k)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : PolynomialGrowth a) (hb : PolynomialGrowth b)
    (H : PairedTwists M N k χ a b) : HasNebentypus χ k (fourier a) := by
  intro γ hγ
  by_cases hc : γ 1 0=0
  · exact upper_triangular χ hpar a γ hc
  obtain ⟨x,y,u,v,p,q,hp,hq,hp',hq',hqmod,hdet,hmat⟩ :=
    prime_diagonal_factorization (max (M*N) 2) γ hγ hc
  have : Fact p.Prime := ⟨hp'⟩
  have : Fact q.Prime := ⟨hq'⟩
  have hMN := Nat.mul_pos hM (Nat.pos_of_ne_zero (NeZero.ne N))
  have cop {t : ℕ} (ht : t.Prime) (h : max (M*N) 2 < t) : t.Coprime (M*N) :=
    ht.coprime_iff_not_dvd.mpr fun hd => (not_lt_of_ge (Nat.le_of_dvd hMN hd))
      ((le_max_left ..).trans_lt h)
  have law := two_prime_law ha0 hb0 ha hb H hk (cop hp' hp) (cop hq' hq)
    (by omega) (by omega) u v hdet
  rw [← hmat, map_mul, map_mul, SlashAction.slash_mul, SlashAction.slash_mul,
    fourier_int_period, hqmod] at law
  have rr := congrArg (fun f : ℍ → ℂ => f ∣[(k : ℤ)] (translation (-(y : ℝ))).toGL) law
  rw [translation_neg, map_inv, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
    ModularForm.smul_slash] at rr
  have yy : (translation (y : ℝ)).toGL⁻¹ = (translation ((-y : ℤ) : ℝ)).toGL := by
    rw [Int.cast_neg, translation_neg, map_inv]
  rw [yy, fourier_int_period] at rr
  change fourier a ∣[(k : ℤ)] (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toGL = _
  simpa [UpperHalfPlane.σ] using rr

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
