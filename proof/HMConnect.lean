import HMComparison

/-!
The common-congruence formula is exactly the trace of σ times the
spectral function of σ⁻¹ᐟ² ρ σ⁻¹ᐟ². The identification is algebraic,
without regularity assumptions on the scalar function.
-/

open Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace HMResidual

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ X : Matrix ι ι ℂ}

/-- Apply the real function to the eigenvalues, allowing repeated eigenvalues. -/
def spectralApply (hX : X.IsHermitian) (f : ℝ → ℝ) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  U * diagonal (fun i ↦ (f (hX.eigenvalues i) : ℂ)) * Uᴴ

/-- The factor is constructed from σ alone. -/
def positiveRoot (hσ : σ.PosDef) : Matrix ι ι ℂ :=
  spectralApply hσ.isHermitian Real.sqrt

theorem positiveRoot_square (hσ : σ.PosDef) :
    positiveRoot hσ * positiveRoot hσ = σ := by
  let U : Matrix ι ι ℂ := hσ.isHermitian.eigenvectorUnitary
  let d : ι → ℂ := fun i ↦ (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hσ.isHermitian.eigenvectorUnitary
  have hd : diagonal d * diagonal d =
      diagonal (fun i ↦ (hσ.isHermitian.eigenvalues i : ℂ)) := by
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    dsimp only [d]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_pos i).le]
  change U * diagonal d * Uᴴ * (U * diagonal d * Uᴴ) = σ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ, hu,
    Matrix.mul_one, Matrix.mul_assoc U, hd]
  have hs := hσ.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  exact hs.symm

theorem positiveRoot_posDef (hσ : σ.PosDef) : (positiveRoot hσ).PosDef := by
  let U : Matrix ι ι ℂ := hσ.isHermitian.eigenvectorUnitary
  let d : ι → ℂ := fun i ↦ (Real.sqrt (hσ.isHermitian.eigenvalues i) : ℂ)
  have hd : (diagonal d).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun _ ↦ Complex.zero_le_real.mpr (Real.sqrt_nonneg _))
  apply (hd.mul_mul_conjTranspose_same U).posDef_iff_isUnit.mpr
  have h := (Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit
  have he := congrArg Matrix.det (positiveRoot_square hσ)
  rw [← he, Matrix.det_mul] at h
  exact (Matrix.isUnit_iff_isUnit_det (positiveRoot hσ)).mpr (isUnit_of_mul_isUnit_left h)

/-- Whiten the first state by the inverse positive square root of the second. -/
def whitened (ρ : Matrix ι ι ℂ) (hσ : σ.PosDef) : Matrix ι ι ℂ :=
  (positiveRoot hσ)⁻¹ * ρ * (positiveRoot hσ)⁻¹

theorem whitened_posSemidef (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    (whitened ρ hσ).PosSemidef := by
  have h := hρ.mul_mul_conjTranspose_same (positiveRoot hσ)⁻¹
  rw [conjTranspose_nonsing_inv, (positiveRoot_posDef hσ).isHermitian.eq] at h
  exact h

/-- The usual trace formula for the maximal divergence. -/
def traceValue (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (f : ℝ → ℝ) : ℝ :=
  (trace (σ * spectralApply (whitened_posSemidef hρ hσ).isHermitian f)).re

/-- A matrix intertwining two real diagonal matrices can have nonzero
entries only where the eigenvalues agree. -/
theorem diagonal_intertwiner {x y : ι → ℝ} {M : Matrix ι ι ℂ}
    (h : diagonal (fun i ↦ (x i : ℂ)) * M = M * diagonal (fun i ↦ (y i : ℂ)))
    (f : ℝ → ℝ) :
    diagonal (fun i ↦ (f (x i) : ℂ)) * M = M * diagonal (fun i ↦ (f (y i) : ℂ)) := by
  ext i j : 1
  rw [diagonal_mul, mul_diagonal]
  by_cases hz : M i j = 0
  · rw [hz, zero_mul, mul_zero]
  · have hh := congrArg (fun N : Matrix ι ι ℂ ↦ N i j) h
    rw [diagonal_mul, mul_diagonal, mul_comm (M i j)] at hh
    have he : x i = y j := Complex.ofReal_injective (mul_right_cancel₀ hz hh)
    rw [he, mul_comm]

/-- Every eigenvector is transformed by the corresponding scalar, without
assuming a simple spectrum or a preferred eigenbasis. -/
theorem spectralApply_intertwiner (hX : X.IsHermitian) {V : Matrix ι ι ℂ} {r : ι → ℝ}
    (h : X * V = V * diagonal (fun i ↦ (r i : ℂ))) (f : ℝ → ℝ) :
    spectralApply hX f * V = V * diagonal (fun i ↦ (f (r i) : ℂ)) := by
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hu' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have he : X = U * diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) * Uᴴ := by
    have h' := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h'
    exact h'
  have H := congrArg (fun N : Matrix ι ι ℂ ↦ Uᴴ * N) h
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu,
    Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ V] at H
  have K := diagonal_intertwiner H f
  change U * diagonal (fun i ↦ (f (hX.eigenvalues i) : ℂ)) * Uᴴ * V = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, K, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hu', Matrix.one_mul]

/-- Equality of the congruence and whitened matrix perspectives themselves,
before taking any trace. -/
theorem perspective_matrix (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    {B : Matrix ι ι ℂ} {r : ι → ℝ}
    (hs : σ = B * Bᴴ) (hp : ρ = B * diagonal (fun i ↦ (r i : ℂ)) * Bᴴ)
    (f : ℝ → ℝ) :
    B * diagonal (fun i ↦ (f (r i) : ℂ)) * Bᴴ =
      positiveRoot hσ * spectralApply (whitened_posSemidef hρ hσ).isHermitian f *
        positiveRoot hσ := by
  let A := positiveRoot hσ
  let V := A⁻¹ * B
  have ha : Aᴴ = A := (positiveRoot_posDef hσ).isHermitian.eq
  have hi := (Matrix.isUnit_iff_isUnit_det A).mp (positiveRoot_posDef hσ).isUnit
  have hsq : A * A = σ := positiveRoot_square hσ
  have hv : V * Vᴴ = 1 := by
    dsimp only [V]
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, ha, ← Matrix.mul_assoc,
      Matrix.mul_assoc A⁻¹, ← hs, ← hsq, Matrix.nonsing_inv_mul_cancel_left A _ hi,
      Matrix.mul_nonsing_inv A hi]
  have hv' : Vᴴ * V = 1 := mul_eq_one_comm.mp hv
  have hf : whitened ρ hσ = V * diagonal (fun i ↦ (r i : ℂ)) * Vᴴ := by
    change A⁻¹ * ρ * A⁻¹ = A⁻¹ * B * _ * (A⁻¹ * B)ᴴ
    rw [hp, conjTranspose_mul, conjTranspose_nonsing_inv, ha]
    simp only [Matrix.mul_assoc]
  have hX : whitened ρ hσ * V = V * diagonal (fun i ↦ (r i : ℂ)) := by
    rw [hf, Matrix.mul_assoc, hv', Matrix.mul_one]
  let F := spectralApply (whitened_posSemidef hρ hσ).isHermitian f
  have he : F = V * diagonal (fun i ↦ (f (r i) : ℂ)) * Vᴴ := by
    rw [← spectralApply_intertwiner (whitened_posSemidef hρ hσ).isHermitian hX f,
      Matrix.mul_assoc, hv, Matrix.mul_one]
  have hb : A * V = B := Matrix.mul_nonsing_inv_cancel_left A B hi
  have hb' : Vᴴ * A = Bᴴ := by rw [← ha, ← conjTranspose_mul, hb]
  change _ = A * F * A
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.mul_assoc _ Vᴴ, hb']

/-- The choice in canonicalValue can be eliminated for every real function. -/
theorem canonical_eq_trace (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (f : ℝ → ℝ) :
    canonicalValue hρ hσ f = traceValue hρ hσ f := by
  obtain ⟨_,_,hs,hp⟩ := (simultaneous_congruence hρ hσ).choose_spec.choose_spec
  unfold canonicalValue perspectiveValue traceValue
  rw [perspective_matrix hρ hσ hs hp f, trace_mul_comm, ← Matrix.mul_assoc,
    positiveRoot_square hσ]

/-- No imaginary component of the trace was discarded. -/
theorem canonical_eq_complex_trace (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (f : ℝ → ℝ) :
    (canonicalValue hρ hσ f : ℂ) =
      trace (σ * spectralApply (whitened_posSemidef hρ hσ).isHermitian f) := by
  let hX := (whitened_posSemidef hρ hσ).isHermitian
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  let d : ι → ℂ := fun i ↦ (f (hX.eigenvalues i) : ℂ)
  have hd : star d = d := by
    funext i
    simp [d]
  have hF : (spectralApply hX f)ᴴ = spectralApply hX f := by
    change (U * diagonal d * Uᴴ)ᴴ = U * diagonal d * Uᴴ
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
      diagonal_conjTranspose, hd, Matrix.mul_assoc]
  rw [canonical_eq_trace]
  unfold traceValue
  rw [← Complex.conj_eq_iff_re, ← Complex.star_def, ← trace_conjTranspose,
    conjTranspose_mul, hσ.isHermitian.eq, hF, trace_mul_comm]

variable {f : ℝ → ℝ} {μ : Measure (Set.Ioo (0 : ℝ) 1)} {a c d : ℝ}

theorem trace_comparison (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (hf : represented f μ a c d) :
    standardValue hρ.isHermitian hσ.isHermitian f ≤ traceValue hρ hσ f := by
  rw [← canonical_eq_trace]
  exact comparison hρ hσ hf

theorem trace_comparison_iff (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (hf : represented f μ a c d) :
    standardValue hρ.isHermitian hσ.isHermitian f = traceValue hρ hσ f ↔
      ρ * σ = σ * ρ ∨ quadraticOnHalfLine f := by
  rw [← canonical_eq_trace]
  exact comparison_iff hρ hσ hf

theorem trace_strict_comparison (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (hf : represented f μ a c d)
    (hn : ¬ quadraticOnHalfLine f) (hc : ρ * σ ≠ σ * ρ) :
    standardValue hρ.isHermitian hσ.isHermitian f < traceValue hρ hσ f := by
  rw [← canonical_eq_trace]
  exact strict_comparison hρ hσ hf hn hc

end HMResidual
