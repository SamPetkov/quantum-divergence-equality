import HMStrict
import Mathlib.Tactic.FieldSimp

/-!
Standard divergence as a weighted scalar sum. The second matrix is
positive definite on the chosen support. No positivity of individual
overlaps is required and zero first eigenvalues are allowed.
-/

noncomputable section
namespace HMResidual

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

/-- Spectral mass assigned to a pair of eigenvectors by the second matrix. -/
def mass (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (k : ι × ι) : ℝ :=
  let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hσ.eigenvectorUnitary
  hσ.eigenvalues k.2 * Complex.normSq ((Uᴴ * V) k.1 k.2)

/-- The scalar argument of the divergence generator. -/
def ratio (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (k : ι × ι) : ℝ :=
  hρ.eigenvalues k.1 / hσ.eigenvalues k.2

theorem mass_nonneg (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (k : ι × ι) :
    0 ≤ mass hρ.isHermitian hσ.isHermitian k :=
  mul_nonneg (hσ.eigenvalues_pos k.2).le (Complex.normSq_nonneg _)

theorem ratio_nonneg (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (k : ι × ι) :
    0 ≤ ratio hρ.isHermitian hσ.isHermitian k :=
  div_nonneg (hρ.eigenvalues_nonneg k.1) (hσ.eigenvalues_pos k.2).le

theorem sum_mass (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    ∑ k, mass hρ.isHermitian hσ.isHermitian k = σ.trace.re := by
  let U : Matrix ι ι ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hσ.isHermitian.eigenvectorUnitary
  have he := trace_left (1 : Matrix ι ι ℂ) (mixed_spectral hσ.isHermitian).1
    (mixed_spectral hσ.isHermitian).2 (mixed_spectral hρ.isHermitian).2
  have hk : Vᴴ * U = (Uᴴ * V)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [conjTranspose_one, Matrix.mul_one] at he
  rw [Finset.sum_comm] at he
  rw [Fintype.sum_prod_type, he, Complex.ofReal_re]
  dsimp only [V, U] at hk
  dsimp only [mass]
  simp only [hk, conjTranspose_apply, Complex.star_def, Complex.normSq_conj]

theorem sum_mass_ratio (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    ∑ k, mass hρ.isHermitian hσ.isHermitian k * ratio hρ.isHermitian hσ.isHermitian k =
      ρ.trace.re := by
  have he := trace_left (1 : Matrix ι ι ℂ) (mixed_spectral hρ.isHermitian).1
    (mixed_spectral hρ.isHermitian).2 (mixed_spectral hσ.isHermitian).2
  simp only [conjTranspose_one, Matrix.mul_one] at he
  rw [Fintype.sum_prod_type, he, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [mass, ratio]
  have hq := (hσ.eigenvalues_pos j).ne'
  field_simp

private theorem scale_resolvent (p q w b : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    (hb : 0 < b) (hb' : b ≤ 1) :
    (p - q)^2 * w / ((1-b)*p + b*q) =
      q*w * ((p/q - 1)^2 / ((1-b)*(p/q) + b)) := by
  have h₁ := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb') hp) (mul_pos hb hq)
  have h₂ := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hb') (div_nonneg hp hq.le)) hb
  field_simp

/-- This includes the quadratic kernel at the right endpoint. -/
theorem petz_eq_sum (hρ : ρ.PosSemidef) (hσ : σ.PosDef) {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1) :
    petz hρ.isHermitian hσ.isHermitian b =
      ∑ k : ι × ι, mass hρ.isHermitian hσ.isHermitian k *
        ((ratio hρ.isHermitian hσ.isHermitian k - 1)^2 /
          ((1-b)*ratio hρ.isHermitian hσ.isHermitian k + b)) := by
  rw [Fintype.sum_prod_type]
  unfold petz
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact scale_resolvent _ _ _ _ (hρ.eigenvalues_nonneg i) (hσ.eigenvalues_pos j) hb hb'

end HMResidual
