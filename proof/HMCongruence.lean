import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt

/-!
The second state supplies an invertible factor. Diagonalizing the first
after whitening gives a common congruence, with no supplied eigenvectors.
-/
noncomputable section
namespace HMResidual

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

private theorem gram_unit (hσ : σ.PosDef) {A : Matrix ι ι ℂ} (ha : σ = A * Aᴴ) :
    IsUnit A := by
  have h := (Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit
  rw [ha, Matrix.det_mul] at h
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_left h)

private theorem factor (hσ : σ.PosDef) : ∃ A : Matrix ι ι ℂ, σ = A * Aᴴ := by
  let U : Matrix ι ι ℂ := hσ.isHermitian.eigenvectorUnitary
  let d : ι → ℂ := fun i ↦ (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ)
  have he : σ = U * diagonal (fun i ↦ (hσ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hσ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hd : star d = d := by
    funext i
    simp [d]
  have hs : diagonal d * diagonal d =
      diagonal (fun i ↦ (hσ.isHermitian.eigenvalues i : ℂ)) := by
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    dsimp only [d]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_pos i).le]
  refine ⟨U * diagonal d, ?_⟩
  rw [conjTranspose_mul, diagonal_conjTranspose, hd,
    ← Matrix.mul_assoc, Matrix.mul_assoc U, hs]
  exact he

/-- Two positive matrices are simultaneously diagonal by congruence when
    the second is positive definite. The first is allowed to be singular. -/
theorem simultaneous_congruence (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    ∃ (B : Matrix ι ι ℂ) (r : ι → ℝ), IsUnit B ∧ (∀ i, 0 ≤ r i) ∧
      σ = B * Bᴴ ∧ ρ = B * diagonal (fun i ↦ (r i : ℂ)) * Bᴴ := by
  obtain ⟨A, hA⟩ := factor hσ
  have hinv := Matrix.mul_nonsing_inv A
    ((Matrix.isUnit_iff_isUnit_det A).mp (gram_unit hσ hA))
  let X := A⁻¹ * ρ * (A⁻¹)ᴴ
  have hX : X.PosSemidef := hρ.mul_mul_conjTranspose_same A⁻¹
  let U : Matrix ι ι ℂ := hX.isHermitian.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have he : X = U * diagonal (fun i ↦ (hX.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hX.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hs : σ = A * U * (A * U)ᴴ := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A, hu, Matrix.mul_one]
    exact hA
  refine ⟨A * U, hX.isHermitian.eigenvalues, gram_unit hσ hs, hX.eigenvalues_nonneg,
    hs, ?_⟩
  have hback : A * X * Aᴴ = ρ := by
    dsimp only [X]
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hinv, Matrix.one_mul,
      Matrix.mul_assoc, ← conjTranspose_mul, hinv, conjTranspose_one, Matrix.mul_one]
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A U,
    Matrix.mul_assoc A, ← he]
  exact hback.symm

end HMResidual
