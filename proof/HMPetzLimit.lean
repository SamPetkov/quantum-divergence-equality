import HMStrict

/-! Regularization of the standard kernel without choosing continuous eigenvectors.
We solve a single Sylvester equation, evaluating its trace in two bases. -/
noncomputable section
namespace HMResidual
open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ D X : Matrix ι ι ℂ}
  {a b e : ℝ}

theorem mixed_shift (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (X : Matrix ι ι ℂ) (a b e : ℝ) (i j : ι) :
    let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
    let V : Matrix ι ι ℂ := hσ.eigenvectorUnitary
    (Uᴴ * (a • (ρ * X) + b • (X * σ) + e • X) * V) i j =
      ↑(a * hρ.eigenvalues i + b * hσ.eigenvalues j + e) * (Uᴴ * X * V) i j := by
  intro U V
  have hu : Uᴴ * ρ = diagonal (fun i ↦ (hρ.eigenvalues i : ℂ)) * Uᴴ :=
    (mixed_spectral hρ).1
  have hv : σ * V = V * diagonal (fun j ↦ (hσ.eigenvalues j : ℂ)) := by
    have h := congrArg Matrix.conjTranspose (mixed_spectral hσ).1
    have he : star (fun j ↦ (hσ.eigenvalues j : ℂ)) =
        (fun j ↦ (hσ.eigenvalues j : ℂ)) :=
      funext fun j ↦ Complex.conj_ofReal (hσ.eigenvalues j)
    simpa only [conjTranspose_mul, hσ.eq, conjTranspose_conjTranspose,
      diagonal_conjTranspose, he] using h
  have h₁ : Uᴴ * (ρ * X) * V = diagonal (fun i ↦ (hρ.eigenvalues i : ℂ)) * (Uᴴ * X * V) := by
    rw [← Matrix.mul_assoc Uᴴ ρ X, hu]
    simp only [Matrix.mul_assoc]
  have h₂ : Uᴴ * (X * σ) * V = (Uᴴ * X * V) * diagonal (fun j ↦ (hσ.eigenvalues j : ℂ)) := by
    rw [Matrix.mul_assoc Uᴴ (X * σ) V, Matrix.mul_assoc X σ V, hv]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h₁, h₂,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, diagonal_mul, mul_diagonal,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem solve_shift (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hw : ∀ i j, 0 < a * hρ.eigenvalues i + b * hσ.eigenvalues j + e)
    (D : Matrix ι ι ℂ) :
    ∃ X, a • (ρ * X) + b • (X * σ) + e • X = D := by
  let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hσ.eigenvectorUnitary
  let w : ι → ι → ℝ := fun i j ↦ a * hρ.eigenvalues i + b * hσ.eigenvalues j + e
  let Y : Matrix ι ι ℂ := Matrix.of (fun i j ↦ (Uᴴ * D * V) i j / (w i j : ℂ))
  let X := U * Y * Vᴴ
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := Unitary.coe_star_mul_self hσ.eigenvectorUnitary
  have hh : Uᴴ * X * V = Y := by
    rw [show X = U * Y * Vᴴ from rfl, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ U, hu,
      Matrix.one_mul, Matrix.mul_assoc Y Vᴴ V, hv, Matrix.mul_one]
  refine ⟨X, ?_⟩
  have h : Uᴴ * (a • (ρ * X) + b • (X * σ) + e • X) * V = Uᴴ * D * V := by
    ext i j : 1
    refine (mixed_shift hρ hσ X a b e i j).trans ?_
    change (w i j : ℂ) * (Uᴴ * X * V) i j = _
    rw [hh]
    have hn : (w i j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i j).ne'
    exact mul_div_cancel₀ _ hn
  have hU : U * Uᴴ = 1 := (mixed_spectral hρ).2
  have hV : V * Vᴴ = 1 := (mixed_spectral hσ).2
  have lift := congrArg (fun Z ↦ U * Z * Vᴴ) h
  simp only [← Matrix.mul_assoc, hU, Matrix.one_mul] at lift
  simpa only [Matrix.mul_assoc, hV, Matrix.mul_one] using lift

theorem eval_shift (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hw : ∀ i j, 0 < a * hρ.eigenvalues i + b * hσ.eigenvalues j + e)
    (hx : a • (ρ * X) + b • (X * σ) + e • X = D) :
    let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
    let V : Matrix ι ι ℂ := hσ.eigenvectorUnitary
    trace (X * Dᴴ) = Complex.ofReal (∑ i, ∑ j,
      Complex.normSq ((Uᴴ * D * V) i j) / (a * hρ.eigenvalues i + b * hσ.eigenvalues j + e)) := by
  intro U V
  have hU : U * Uᴴ = 1 := (mixed_spectral hρ).2
  have hV : V * Vᴴ = 1 := (mixed_spectral hσ).2
  have he : trace (X * Dᴴ) = trace ((Uᴴ * X * V) * (Uᴴ * D * V)ᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, hV, Matrix.one_mul,
        ← Matrix.mul_assoc X Dᴴ U, ← Matrix.mul_assoc Uᴴ _ U, trace_mul_comm _ U,
        ← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]
  rw [he, Matrix.trace, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  let w := a * hρ.eigenvalues i + b * hσ.eigenvalues j + e
  have hn : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i j).ne'
  have h : (Uᴴ * D * V) i j = (w : ℂ) * (Uᴴ * X * V) i j := by
    rw [← hx]
    exact mixed_shift hρ hσ X a b e i j
  rw [conjTranspose_apply, Complex.star_def, Complex.ofReal_div, ← Complex.mul_conj,
    eq_div_iff hn]
  rw [mul_comm _ (w : ℂ), ← mul_assoc, ← h]

theorem petz_regularize_le (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hb : 0 < b) (hb' : b < 1) (he : 0 < e)
    (hr : (ρ + e • (1 : Matrix ι ι ℂ)).PosDef)
    (hs : (σ + e • (1 : Matrix ι ι ℂ)).PosDef) :
    petz hr.isHermitian hs.isHermitian b ≤ petz hρ.isHermitian hσ.isHermitian b := by
  have ha := sub_pos.mpr hb'
  have hn (i j : ι) : 0 ≤ (1-b) * hρ.isHermitian.eigenvalues i + b * hσ.isHermitian.eigenvalues j :=
    add_nonneg (mul_nonneg ha.le (hρ.eigenvalues_nonneg i))
      (mul_nonneg hb.le (hσ.eigenvalues_nonneg j))
  have hw (i j : ι) := add_pos_of_nonneg_of_pos (hn i j) he
  obtain ⟨X,hx⟩ := solve_shift hρ.isHermitian hσ.isHermitian hw (ρ - σ)
  have hy : (1-b) • ((ρ + e • (1 : Matrix ι ι ℂ)) * X) +
      b • (X * (σ + e • (1 : Matrix ι ι ℂ))) + (0:ℝ) • X =
      (ρ + e • (1 : Matrix ι ι ℂ)) - (σ + e • (1 : Matrix ι ι ℂ)) := by
    rw [add_sub_add_right_eq_sub, zero_smul, add_zero, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_add b,
      add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]
    exact hx
  have hp (i j : ι) : 0 < (1-b) * hr.isHermitian.eigenvalues i + b * hs.isHermitian.eigenvalues j + 0 :=
    by rw [add_zero]; exact add_pos (mul_pos ha (hr.eigenvalues_pos i)) (mul_pos hb (hs.eigenvalues_pos j))
  have hh := (eval_shift hr.isHermitian hs.isHermitian hp hy).symm
  rw [add_sub_add_right_eq_sub] at hh
  have eq := Complex.ofReal_injective (hh.trans (eval_shift hρ.isHermitian hσ.isHermitian hw hx))
  simp only [add_zero] at eq
  rw [petz_eq_contrast, petz_eq_contrast, add_sub_add_right_eq_sub]
  unfold contrast
  rw [eq]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rcases (hn i j).eq_or_lt with h | h
  · have hi := (add_eq_zero_iff_of_nonneg
      (mul_nonneg ha.le (hρ.eigenvalues_nonneg i))
      (mul_nonneg hb.le (hσ.eigenvalues_nonneg j))).mp h.symm
    have hpi := (mul_eq_zero.mp hi.1).resolve_left ha.ne'
    have hqj := (mul_eq_zero.mp hi.2).resolve_left hb.ne'
    have hem := mixed_shift hρ.isHermitian hσ.isHermitian (1 : Matrix ι ι ℂ) 1 (-1) 0 i j
    simp only [Matrix.mul_one, Matrix.one_mul, one_smul, neg_one_smul, zero_smul, add_zero,
      ← sub_eq_add_neg, hpi, hqj, mul_zero, Complex.ofReal_zero, zero_mul] at hem
    rw [hem, map_zero, zero_div, zero_div]
  · exact div_le_div_of_nonneg_left (Complex.normSq_nonneg _) h (le_add_of_nonneg_right he.le)

end HMResidual
