import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Equality in the mixed resolvent kernel

In the joint support let M = (1-b)ρ + bσ and D = ρ - σ.
Vanishing of the weighted skew part of M⁻¹D forces ρ and σ to commute.
Only M has to be invertible. No eigenvector argument enters this step.
-/

open Matrix
open scoped ComplexOrder

namespace KernelEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The noncommutative two-by-two change of coordinates with an arbitrary middle factor. -/
theorem blend_identity (ρ σ K : Matrix ι ι ℂ) (b : ℝ) :
    let M := (1 - b) • ρ + b • σ
    let D := ρ - σ
    D * K * M - M * K * D = ρ * K * σ - σ * K * ρ := by
  intro M D
  have hm : M = ρ - b • D := by
    dsimp only [M, D]
    rw [sub_smul, one_smul, smul_sub]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_comm, add_left_comm]
  rw [hm, mul_sub, sub_mul ρ (b • D) K, sub_mul (ρ * K) _ D,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    sub_sub_sub_cancel_right]
  dsimp only [D]
  rw [sub_mul, sub_mul, mul_sub, sub_sub_sub_cancel_left]

/-- Equality in the weighted skew condition is equivalent to commutation on the joint
support. This version applies to arbitrary Hermitian inputs with invertible mixture. -/
theorem skew_zero_iff {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (b : ℝ) (hu : IsUnit ((1 - b) • ρ + b • σ)) :
    let M := (1 - b) • ρ + b • σ
    let L := M⁻¹ * (ρ - σ)
    ρ * (L - Lᴴ) * σ = 0 ↔ ρ * σ = σ * ρ := by
  intro M L
  let D := ρ - σ
  let W := M⁻¹
  let K := W * D - D * W
  have hM : M.IsHermitian :=
    (hρ.smul (show IsSelfAdjoint (1 - b) from by simp [IsSelfAdjoint])).add
      (hσ.smul (show IsSelfAdjoint b from by simp [IsSelfAdjoint]))
  have hD : Dᴴ = D := (hρ.sub hσ).eq
  have hW : Wᴴ = W := hM.inv.eq
  have hK : Kᴴ = -K := by
    dsimp only [K]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hD, hW, neg_sub]
  have hL : L - Lᴴ = K := by
    change W * D - (W * D)ᴴ = _
    rw [conjTranspose_mul, hD, hW]
  have hdet : IsUnit M.det := (M.isUnit_iff_isUnit_det).mp hu
  have hMW : M * W = 1 := M.mul_nonsing_inv hdet
  have hWM : W * M = 1 := M.nonsing_inv_mul hdet
  have hc : D * M - M * D = ρ * σ - σ * ρ := by
    simpa only [Matrix.mul_one] using blend_identity ρ σ 1 b
  rw [hL]
  constructor
  · intro hx
    have hy : σ * K * ρ = 0 := by
      have h := congrArg Matrix.conjTranspose hx
      simpa only [conjTranspose_mul, hρ.eq, hσ.eq, hK, mul_neg, neg_mul, neg_eq_zero,
        conjTranspose_zero, mul_assoc] using h
    have he : D * K * M = M * K * D := by
      apply sub_eq_zero.mp
      calc
        _ = ρ * K * σ - σ * K * ρ := blend_identity ρ σ K b
        _ = 0 := by rw [hx, hy, sub_self]
    have hi : W * D * K = K * D * W := by
      calc
        _ = W * (D * K * M) * W := by
          rw [mul_assoc W (D * K * M) W, mul_assoc (D * K) M W, hMW, mul_one, mul_assoc]
        _ = K * D * W := by
          rw [he, ← mul_assoc W (M * K) D, ← mul_assoc W M K, hWM, one_mul]
    have hk : K = 0 := by
      apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      have hke : Kᴴ = D * W - W * D := by rw [hK]; exact neg_sub _ _
      rw [hke, sub_mul, trace_sub, trace_mul_cycle D W K, hi, sub_self]
    have hw : W * D = D * W := sub_eq_zero.mp hk
    have hm : D * M = M * D := by
      calc
        _ = M * (W * D) * M := by rw [← mul_assoc M W D, hMW, one_mul]
        _ = M * D := by rw [hw, ← mul_assoc M D W, mul_assoc (M * D) W M, hWM, mul_one]
    exact sub_eq_zero.mp (hc.symm.trans (sub_eq_zero.mpr hm))
  · intro hc0
    have hm : D * M = M * D := sub_eq_zero.mp (hc.trans (sub_eq_zero.mpr hc0))
    have hw : W * D = D * W := by
      calc
        _ = W * (D * M) * W := by
          rw [mul_assoc W (D * M) W, mul_assoc D M W, hMW, mul_one]
        _ = D * W := by rw [hm, ← mul_assoc W M D, hWM, one_mul]
    have hk : K = 0 := sub_eq_zero.mpr hw
    rw [hk, mul_zero, zero_mul]

/-- The support-contained case, after compressing to the support of σ. -/
theorem supported_skew_zero_iff {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosDef) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    let M := (1 - b) • ρ + b • σ
    let L := M⁻¹ * (ρ - σ)
    ρ * (L - Lᴴ) * σ = 0 ↔ ρ * σ = σ * ρ :=
  skew_zero_iff hρ.isHermitian hσ.isHermitian b
    (PosDef.posSemidef_add (hρ.smul (sub_nonneg.mpr hb')) (hσ.smul hb)).isUnit

end KernelEquality
