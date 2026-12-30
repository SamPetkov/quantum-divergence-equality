import HMStrict

/-!
The scalar measure for the maximal divergence comes from a simultaneous
congruence, not a simultaneous unitary diagonalization. Its weights are the
squared column norms of the congruence matrix. The endpoint b = 1 is allowed
because it gives the quadratic moment of the same scalar measure.
-/

open Matrix
noncomputable section
namespace HMResidual

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ B : Matrix ι ι ℂ} {r : ι → ℝ}

theorem maximal_trace (B : Matrix ι ι ℂ) (t : ι → ℝ) :
    (trace (B * diagonal (fun i ↦ (t i : ℂ)) * Bᴴ)).re =
      ∑ i, ((Bᴴ * B) i i).re * t i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

omit [DecidableEq ι] in
theorem maximal_mass (hs : σ = B * Bᴴ) :
    (∑ i, ((Bᴴ * B) i i).re) = (trace σ).re := by
  rw [hs, trace_mul_comm B Bᴴ, Matrix.trace, Complex.re_sum]
  rfl

theorem maximal_mean (hp : ρ = B * diagonal (fun i ↦ (r i : ℂ)) * Bᴴ) :
    (∑ i, ((Bᴴ * B) i i).re * r i) = (trace ρ).re := by
  rw [hp, maximal_trace]

omit [DecidableEq ι] in
theorem maximal_weight_nonneg (B : Matrix ι ι ℂ) (i : ι) :
    0 ≤ ((Bᴴ * B) i i).re := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private def spread (B : Matrix ι ι ℂ) (t : ι → ℝ) :=
  B * diagonal (fun i ↦ (t i : ℂ)) * Bᴴ

private theorem spread_one (B : Matrix ι ι ℂ) :
    spread B (fun _ ↦ 1) = B * Bᴴ := by
  simp only [spread, Complex.ofReal_one, diagonal_one, Matrix.mul_one]

private theorem spread_sub (B : Matrix ι ι ℂ) (x y : ι → ℝ) :
    spread B x - spread B y = spread B (fun i ↦ x i - y i) := by
  simp only [spread, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub, Complex.ofReal_sub]

private theorem spread_blend (B : Matrix ι ι ℂ) (x y : ι → ℝ) (a b : ℝ) :
    a • spread B x + b • spread B y = spread B (fun i ↦ a * x i + b * y i) := by
  unfold spread
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul b, ← Matrix.mul_smul B b,
    ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_smul, ← diagonal_smul, diagonal_add]
  simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]

private theorem spread_ratio (hB : IsUnit B) (x y : ι → ℝ) (hy : ∀ i, 0 < y i) :
    spread B x * (spread B y)⁻¹ * spread B x =
      spread B (fun i ↦ (x i)^2 / y i) := by
  let X := diagonal (fun i ↦ (x i : ℂ))
  let Y := diagonal (fun i ↦ (y i : ℂ))
  have hi : Y⁻¹ = diagonal (fun i ↦ (((y i)⁻¹ : ℝ) : ℂ)) := by
    apply Matrix.inv_eq_right_inv
    unfold Y
    rw [diagonal_mul_diagonal]
    have h : (fun i ↦ (y i : ℂ) * (((y i)⁻¹ : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hy i).ne', Complex.ofReal_one]
    rw [h, diagonal_one]
  have hb : B⁻¹ * B = 1 := B.nonsing_inv_mul (B.isUnit_iff_isUnit_det.mp hB)
  have hc : Bᴴ * (Bᴴ)⁻¹ = 1 := by
    rw [← conjTranspose_nonsing_inv, ← conjTranspose_mul, hb, conjTranspose_one]
  change B * X * Bᴴ * (B * Y * Bᴴ)⁻¹ * (B * X * Bᴴ) = _
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev B, ← Matrix.mul_assoc _ (Bᴴ)⁻¹ (Y⁻¹ * B⁻¹),
    Matrix.mul_assoc (B * X) Bᴴ, hc, Matrix.mul_one,
    Matrix.mul_assoc _ X Bᴴ, ← Matrix.mul_assoc _ B, ← Matrix.mul_assoc _ Y⁻¹ B⁻¹,
    Matrix.mul_assoc _ B⁻¹ B, hb, Matrix.mul_one]
  rw [hi, Matrix.mul_assoc B X, Matrix.mul_assoc B _ (X * Bᴴ),
    ← Matrix.mul_assoc _ X Bᴴ, ← Matrix.mul_assoc B _ Bᴴ]
  unfold X spread
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 3
  funext i
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv, div_eq_mul_inv, sq]
  ring

theorem maximal_eq_sum (hB : IsUnit B) (hr : ∀ i, 0 ≤ r i)
    (hs : σ = B * Bᴴ) (hp : ρ = B * diagonal (fun i ↦ (r i : ℂ)) * Bᴴ)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    maximal ρ σ b = ∑ i, ((Bᴴ * B) i i).re * ((r i - 1)^2 / ((1-b)*r i + b)) := by
  have he : ρ = spread B r := hp
  have hf : σ = spread B (fun _ ↦ 1) := hs.trans (spread_one B).symm
  have hy : ∀ i, 0 < (1-b) * r i + b :=
    fun i ↦ add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb') (hr i)) hb
  rw [maximal, he, hf, spread_sub, spread_blend]
  simp only [mul_one]
  rw [spread_ratio hB _ _ hy, spread, maximal_trace]

end HMResidual
