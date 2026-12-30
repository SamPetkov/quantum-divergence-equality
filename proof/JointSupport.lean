import KernelEquality

/-!
# Positivity on the joint support

A sum of positive semidefinite matrices is positive definite exactly when
their common kernel is trivial. On that support every interior convex mixture
is invertible, even if both matrices have nontrivial kernels.
-/

open Matrix
open scoped ComplexOrder

namespace KernelEquality

variable {ι : Type*} [Fintype ι] {ρ σ : Matrix ι ι ℂ}

/-- The kernel intersection condition for the two compressed matrices. -/
theorem joint_sum_posdef_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (ρ + σ).PosDef ↔ ∀ x : ι → ℂ, ρ *ᵥ x = 0 → σ *ᵥ x = 0 → x = 0 := by
  constructor
  · intro hu x hx hy
    apply hu.mulVec_injective
    rw [add_mulVec, hx, hy, add_zero, mulVec_zero]
  · intro hu
    apply PosDef.of_dotProduct_mulVec_pos (hρ.isHermitian.add hσ.isHermitian)
    intro x hne
    rw [add_mulVec, dotProduct_add]
    have h₁ := hρ.dotProduct_mulVec_nonneg x
    have h₂ := hσ.dotProduct_mulVec_nonneg x
    apply lt_of_le_of_ne (add_nonneg h₁ h₂)
    intro hz
    obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp hz.symm
    exact hne (hu x (hρ.dotProduct_mulVec_zero_iff.mp hx) (hσ.dotProduct_mulVec_zero_iff.mp hy))

/-- The mixture is invertible on the support of the sum. -/
theorem joint_invertible [DecidableEq ι] (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hu : (ρ + σ).PosDef) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    IsUnit ((1 - b) • ρ + b • σ) := by
  have ha := sub_pos.mpr hb'
  apply PosDef.isUnit
  apply (joint_sum_posdef_iff (hρ.smul ha.le) (hσ.smul hb.le)).mpr
  intro x hx hy
  rw [smul_mulVec] at hx hy
  apply (joint_sum_posdef_iff hρ hσ).mp hu x
  · have h := congrArg (fun y : ι → ℂ => (1 - b)⁻¹ • y) hx
    simpa only [inv_smul_smul₀ ha.ne', smul_zero] using h
  · have h := congrArg (fun y : ι → ℂ => b⁻¹ • y) hy
    simpa only [inv_smul_smul₀ hb.ne', smul_zero] using h

end KernelEquality
