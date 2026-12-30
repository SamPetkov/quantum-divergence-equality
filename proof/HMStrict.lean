import HMBridge
import KernelEquality
import Mathlib.Analysis.Matrix.PosDef

/-! Strict comparison for a single interior kernel on the support of σ. -/
noncomputable section
namespace HMResidual

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

theorem mixed_spectral (hρ : ρ.IsHermitian) :
    let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
    Uᴴ * ρ = diagonal (fun i ↦ (hρ.eigenvalues i : ℂ)) * Uᴴ ∧ U * Uᴴ = 1 := by
  intro U
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have he : Uᴴ * ρ * U = diagonal (fun i ↦ (hρ.eigenvalues i : ℂ)) := by
    have h := hρ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  refine ⟨?_, hU⟩
  rw [← he, Matrix.mul_assoc (Uᴴ * ρ) U Uᴴ, hU, Matrix.mul_one]

/-- Standard resolvent contrast at b, with both spectral resolutions from Mathlib. -/
def petz (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (b : ℝ) : ℝ :=
  let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hσ.eigenvectorUnitary
  ∑ i, ∑ j, (hρ.eigenvalues i - hσ.eigenvalues j)^2 *
    Complex.normSq ((Uᴴ * V) i j) / ((1-b) * hρ.eigenvalues i + b * hσ.eigenvalues j)

/-- Maximal resolvent contrast at b in trace form. -/
def maximal (R S : Matrix ι ι ℂ) (b : ℝ) : ℝ :=
  (trace ((R - S) * ((1-b) • R + b • S)⁻¹ * (R - S))).re

theorem petz_eq_contrast (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (b : ℝ) :
    let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
    let V : Matrix ι ι ℂ := hσ.eigenvectorUnitary
    petz hρ hσ b = contrast (1-b) b hρ.eigenvalues hσ.eigenvalues (Uᴴ * (ρ - σ) * V) := by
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
  have hm (i j : ι) : (Uᴴ * (ρ - σ) * V) i j =
      ((hρ.eigenvalues i - hσ.eigenvalues j : ℝ) : ℂ) * (Uᴴ * V) i j := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hu, Matrix.mul_assoc _ Uᴴ V,
      Matrix.mul_assoc Uᴴ σ V, hv, ← Matrix.mul_assoc Uᴴ V, Matrix.sub_apply,
      diagonal_mul, mul_diagonal, Complex.ofReal_sub]
    ring
  unfold petz contrast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hm, map_mul, Complex.normSq_ofReal, sq]

/-- No simultaneous eigenbasis or inverse is supplied by the caller.
    Only the second state must be invertible. -/
theorem strict_resolvent (hρ : ρ.PosSemidef) (hσ : σ.PosDef) {b : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hne : ρ * σ ≠ σ * ρ) :
    petz hρ.isHermitian hσ.isHermitian b < maximal ρ σ b := by
  have hu := mixed_spectral hρ.isHermitian
  have hv := mixed_spectral hσ.isHermitian
  have hunit := (PosDef.posSemidef_add (hρ.smul (sub_nonneg.mpr hb'.le)) (hσ.smul hb)).isUnit
  have hg := kernel_gap_and_equality hρ.isHermitian hσ.isHermitian hu.1 hv.1 hu.2 hv.2
    hρ.eigenvalues_nonneg hσ.eigenvalues_pos hb hb' hunit
  rw [petz_eq_contrast]
  apply lt_of_le_of_ne hg.1
  intro heq
  exact hne ((KernelEquality.supported_skew_zero_iff hρ hσ hb hb'.le).mp
    (hg.2 heq.symm))


/-- Every nonzero finite positive combination of interior resolvents is strict. -/
theorem finite_mixture_strict {κ : Type*} [Fintype κ]
    (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (hne : ρ * σ ≠ σ * ρ)
    (b w : κ → ℝ) (hb : ∀ t, 0 < b t) (hb' : ∀ t, b t < 1)
    (hw : ∀ t, 0 ≤ w t) (hpos : ∃ t, 0 < w t) :
    (∑ t, w t * petz hρ.isHermitian hσ.isHermitian (b t)) <
      ∑ t, w t * maximal ρ σ (b t) := by
  obtain ⟨i, hi⟩ := hpos
  have h (t : κ) := strict_resolvent hρ hσ (hb t) (hb' t) hne
  apply Finset.sum_lt_sum
  · exact fun t _ ↦ mul_le_mul_of_nonneg_left (h t).le (hw t)
  · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩

end HMResidual
